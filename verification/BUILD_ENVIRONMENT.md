# Release validation environment

The exported project was built in its own new Lake build directory. A
directory junction supplied the already downloaded third-party packages
from the original research environment. The mathlib checkout was verified
clean and at the committed revision. No original project build products
were copied into the exported project's build directory.

The verifier then ran the fresh endpoint checks and the axiom audit listed
in `current/receipt.json`. Third-party compiled caches were reused. This is
a clean build of the exported project sources, not a from-source rebuild
of every third-party dependency. The GitHub workflow independently fetches
the pinned dependencies and runs the same verifier on Linux.

The local verification ran on Windows. The prepared GitHub workflow has not
been run on GitHub because no public repository has yet been created.

## GitHub verification

The receipts included in the fixed Zenodo v1.0.0 archive are preserved in
`verification/zenodo-v1.0.0/`. Each GitHub Actions run produces fresh logs
and a receipt in `verification/current/` and retains them as a workflow artifact.
The Lean sources, accepted statement specification and pinned configuration
are unchanged from the Zenodo archive.
