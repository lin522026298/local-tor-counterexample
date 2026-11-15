"""Check a standalone proof package with the pinned Lean toolchain.

Run from the repository root with Python 3.10 or newer. Only the Python
standard library is used. The Lake executable must be on PATH, or set
LEAN_RELEASE_LAKE to its absolute path.
"""
from pathlib import Path
import datetime as dt
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
SPEC = json.loads((ROOT / 'verification' / 'accepted-source.json').read_text(encoding='utf-8'))
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def strip_comments(text):
    out = []
    i = depth = 0
    quoted = False
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth += 1; i += 2
            elif text.startswith('-/', i):
                depth -= 1; i += 2
            else:
                if text[i] == '\n': out.append('\n')
                i += 1
        elif quoted:
            if text[i] == '\\': i += 2
            elif text[i] == '"': quoted = False; out.append(' '); i += 1
            else:
                if text[i] == '\n': out.append('\n')
                i += 1
        elif text.startswith('/-', i): depth = 1; i += 2
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        elif text[i] == '"': quoted = True; out.append(' '); i += 1
        else: out.append(text[i]); i += 1
    if depth: raise ValueError('Unclosed Lean block comment')
    return ''.join(out)


def main():
    started = time.monotonic()
    result_dir = ROOT / 'verification' / 'current'
    result_dir.mkdir(parents=True, exist_ok=True)
    mismatches = [p for p, h in SPEC['project_source_sha256'].items()
                  if not (ROOT/p).is_file() or hashlib.sha256((ROOT/p).read_bytes()).hexdigest() != h]
    if mismatches: raise RuntimeError('Source hash mismatch: '+', '.join(mismatches))
    for name, expected_hash in SPEC['config_sha256'].items():
        if hashlib.sha256((ROOT/name).read_bytes()).hexdigest() != expected_hash:
            raise RuntimeError('Pinned configuration changed: '+name)
    toolchain = (ROOT/'lean-toolchain').read_text().strip()
    if toolchain != SPEC['toolchain']:
        raise RuntimeError('Lean toolchain identifier differs from the accepted specification')
    forbidden = []
    for p in SPEC['project_source_sha256']:
        code = strip_comments((ROOT/p).read_text(encoding='utf-8-sig'))
        for pattern in (r'\bsorry\b',r'\badmit\b',r'\baxiom\b',r'\bnative_decide\b',r'\bunsafe\b',r'\bimplemented_by\b'):
            if re.search(pattern, code): forbidden.append({'file':p,'pattern':pattern})
    if forbidden: raise RuntimeError('Forbidden proof-source construct: '+json.dumps(forbidden))
    lake = os.environ.get('LEAN_RELEASE_LAKE') or shutil.which('lake')
    if not lake: raise RuntimeError('Install elan and make lake available on PATH.')
    actual_version = subprocess.check_output([lake,'env','lean','--version'],cwd=ROOT,text=True).strip()
    expected_version = SPEC['toolchain'].rsplit(':',1)[-1].removeprefix('v')
    version_match = re.search(r'Lean \(version\s+([^\s,)]+)',actual_version)
    if not version_match or version_match.group(1) != expected_version:
        raise RuntimeError('The running Lean version differs from the pinned toolchain: '+actual_version)
    checks = []
    jobs = [('build',['build',SPEC['target']])]
    jobs += [(f'fresh_endpoint_{i+1}',['env','lean',p]) for i,p in enumerate(SPEC['fresh_sources'])]
    jobs += [('axioms',['env','lean',SPEC['audit_source']])]
    all_axioms = {}
    for name, args in jobs:
        begin = time.monotonic()
        completed = subprocess.run([lake,*args],cwd=ROOT,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        data = completed.stdout
        (result_dir/(name+'.txt')).write_bytes(data)
        output = data.decode('utf-8',errors='replace')
        checks.append({'name':name,'exit_code':completed.returncode,'seconds':round(time.monotonic()-begin,3),
                       'log':f'verification/current/{name}.txt','log_sha256':hashlib.sha256(data).hexdigest(),
                       'warnings':len(re.findall(r'\bwarning:',output))})
        print(f'{name}: exit {completed.returncode}',flush=True)
        if completed.returncode:
            print(output[-10000:]); raise RuntimeError(f'{name} failed')
        if name == 'axioms':
            for declaration, body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",output):
                all_axioms[declaration] = sorted(x.strip() for x in body.split(',') if x.strip())
    expected = set(SPEC['expected_axiom_declarations'])
    if set(all_axioms) != expected:
        raise RuntimeError('Axiom declaration set differs from the accepted endpoint audit.')
    unexpected = sorted({a for values in all_axioms.values() for a in values}-ALLOWED)
    if unexpected: raise RuntimeError('Unexpected axioms: '+', '.join(unexpected))
    # Check Lake's resolved dependency and the checkout actually used for compilation.
    lock = json.loads((ROOT/'lake-manifest.json').read_text(encoding='utf-8-sig'))
    mathlib = next(p for p in lock['packages'] if p['name']=='mathlib')
    if mathlib['rev'] != SPEC['mathlib_rev']: raise RuntimeError('mathlib lock revision changed')
    checkout = ROOT/'.lake/packages/mathlib'
    revision = subprocess.check_output(['git','-C',str(checkout),'rev-parse','HEAD'],text=True).strip()
    dirty = subprocess.check_output(['git','-C',str(checkout),'status','--porcelain'],text=True).strip()
    if revision != SPEC['mathlib_rev'] or dirty: raise RuntimeError('mathlib checkout is not the clean pinned revision')
    report = {'checked_at_utc':dt.datetime.now(dt.timezone.utc).isoformat(),'accepted':True,
              'toolchain':toolchain,'actual_lean_version':actual_version,'config_sha256':SPEC['config_sha256'],
              'verifier_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'mathlib_rev':revision,
              'source_files':len(SPEC['project_source_sha256']),'source_mismatches':mismatches,
              'forbidden_constructs':forbidden,'terminal_axioms':all_axioms,'unexpected_axioms':unexpected,
              'checks':checks,'elapsed_seconds':round(time.monotonic()-started,3)}
    (result_dir/'receipt.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print('Accepted standalone proof package.',flush=True)


if __name__ == '__main__':
    main()
