# A counterexample to local Tor-length bounds

[![Check Lean proof](https://github.com/lin522026298/local-tor-counterexample/actions/workflows/lean.yml/badge.svg)](https://github.com/lin522026298/local-tor-counterexample/actions/workflows/lean.yml)

[Read the paper](paper/main.pdf) · [Hexagon 2611.01099v1](https://hexagonmath.org/2611.01099v1) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24242080)

This repository contains the paper and its Lean 4 proof companion.

## Reproduce the proof

Install [elan](https://github.com/leanprover/elan) and Git, then run from this directory:

```sh
lake exe cache get
python3 tools/verify.py
```

On Windows, replace `python3` with `python` if appropriate. The verifier uses
only Python's standard library. The committed toolchain and Lake lock fix the
Lean and mathlib versions. The verifier compiles the endpoint, re-elaborates
the main source files, checks the original source hashes and reports all
terminal axioms. Its output is written to `verification/current/`.

Main declaration: `Gerstenhaber.LocalTorCounterexample.Counterexample16.actual_local_tor_counterexample`.

## Paper and formal statements

See `paper/main.pdf`, `paper/main.tex` and `verification/STATEMENT_MAP.md`.
The proof sources were exported without changes from the accepted import
closure. `verification/accepted-source.json` records their hashes and the
historical verification date.

## Citation and release metadata

Author: Yan-cheng Lin. See `CITATION.cff` for the prepared citation metadata.
ORCID: [0009-0000-8474-1268](https://orcid.org/0009-0000-8474-1268).
Correspondence: [lin522026298@outlook.com](mailto:lin522026298@outlook.com).
Paper DOI: [10.5281/zenodo.24242080](https://doi.org/10.5281/zenodo.24242080). The preprint and fixed source archive were published on 15 November 2026.
The listed hospital is the author's current affiliation. The author conducted this research independently.
Repository: [local-tor-counterexample](https://github.com/lin522026298/local-tor-counterexample).

## Licenses

The Lean sources and verification tools use the MIT license. The paper and its
TeX sources use CC BY 4.0; see `paper/LICENSE`. Third-party dependencies retain
their licenses.
