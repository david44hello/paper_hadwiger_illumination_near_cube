<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked the proofs. Comparator matched the statements.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proof terms and their axiom lists check. | passed |
| nanoda | A separate kernel validates the exported results. | passed |
| Comparator | The solution agrees with the separate statement file. | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hadwiger_illumination_near_cube/
<!-- LIVE-LINKS-END -->

# In Every Dimension, Hadwiger's (1957) Illumination Conjecture Holds Within Banach–Mazur Distance 3/2 of the Cube

Theorem numbers as in version 1 of the paper.

[Paper](https://doi.org/10.5281/zenodo.25807623) · [Claim map](CLAIM_MAP.tsv) · [Guide to the proofs](WHAT_TO_READ.md)

Every convex body in positive dimension n within Banach–Mazur distance 3/2 of the cube can be illuminated by at most 2^n directions. It needs all 2^n exactly when it is a parallelotope. The theorem allows translations of the inner cube and requires neither symmetry nor smoothness.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hadwiger_illumination_near_cube).

## Scope

The 50 comparison statements cover the 19 theorems and four corollaries below, Proposition 5.1, the existence of symmetric and nonsymmetric examples with distance tending to two, and Remark 14.2. Several results have separate statements for their different parts. All 50 are proved directly from the standard axioms. There are no additional axioms, assumed mathematical results or assumed computer checks.

| Part | Results in version 1 | Subject |
| --- | --- | --- |
| I | Theorems 1.1 and 1.3, Corollary 1.2, Proposition 5.1 and examples | Translated cubes, half-size cubes and distances tending to two |
| II | Theorems 6.1–6.4, 8.5 and 10.1, Corollaries 8.4 and 10.3 | Vertex stability for bodies that need 2^n − k directions, the sharp transition at k = n−1 and weighted caps |
| III | Theorems 12.1–12.3, Remark 14.2 | Universal lists, their growth rate, truncation and rigidity |
| IV | Theorems 17.1, 17.3, 17.4 and 17.6, Corollary 17.2 | Cube face contacts, universal lists, obstructions and savings |
| V | Theorems 23.1–23.4 | Open edges, binary codes, sharp maxima and unequal flat cuts |

The [claim map](CLAIM_MAP.tsv) gives each Lean name and its location in the paper. The comparison covers the results in the table. The guide explains where the proof takes a different route. Other propositions and remarks, intermediate lemmas, background results and numerical illustrations are outside the comparison unless included in one of the listed statements. The general illumination conjecture remains open.

## How to verify

Install Lean 4.37.1 with Lake and use the Mathlib revision pinned in this directory. From this directory run

```sh
bash scripts/check.sh
```

This builds the library, prints the types and axiom lists in [PrintAxioms.lean](PrintAxioms.lean) and ends with `All 50 declarations checked` on success.

To check that the proofs have the stated types, run

```sh
lake --no-cache comparator
```

A successful comparison ends with `Your solution is okay!`. The proof library is imported by [NearCube.lean](NearCube.lean). Its statements are compared with [Challenge.lean](Challenge.lean). Only this independent specification contains the 50 intentional open proofs. The proof library never imports it. [comparator.json](comparator.json) lists the targets and permitted axioms.

The geometry library adapts results from [the earlier formalization on line projections](https://github.com/david44hello/paper_hadwiger_illumination_projections/commit/28b3d26fbc0d3e4075e6338bc63b33c4c827600e). The [proof guide](WHAT_TO_READ.md) identifies the material used here.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).
