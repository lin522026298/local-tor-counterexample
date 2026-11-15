# Zenodo record fields

`zenodo.json` is a field reference using Zenodo's current record metadata
structure. The planned upload uses the web form. Add the actual publication
date and the DOI reserved for the draft when that record is created.

Declare both rights entries in the license selector:

| Material | License |
|---|---|
| Paper PDF and TeX inputs in `paper/` | CC BY 4.0 |
| Lean project sources and verification tools | MIT |

The description and the license files identify this division. Zenodo
supports mixed-license uploads:
https://help.zenodo.org/docs/deposit/describe-records/licenses/

This file contains metadata only, with no account credentials or publication
action. The public DOI and repository URL are added after their records exist.
