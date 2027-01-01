# In Every Dimension, Hadwiger's (1957) Illumination Conjecture Holds Within Banach–Mazur Distance 3/2 of the Cube

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/JBLTL.KBJPF  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25807623  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25807622

## Abstract

Hadwiger's illumination conjecture says that the boundary of every convex body in ℝⁿ can be illuminated by at most 2ⁿ directions, and that only parallelotopes need all 2ⁿ. We prove it, in every dimension, for all convex bodies whose Banach–Mazur distance from the cube is at most 3/2. No symmetry or smoothness is needed. Livshyts and Tikhomirov proved this in a neighborhood of the cube that depends on the dimension. The conjecture also holds if the body lies in Q=[−1,1]ⁿ and contains the 2n cubes of half the size centered at the points ±0.29eⱼ. Such bodies can have distances from the cube that tend to 2. We then study how many directions can be saved. If a body contains Q/√2, lies in Q, and needs 2ⁿ−k directions, where n is large and k ≤ 2^(0.605n), then it has a unique enclosing parallelotope of least volume, and at least k and at most 8k of the vertices of this parallelotope lie outside the body. For large n the inner cube can be replaced by a truncated cube: the conjecture holds for every body that lies in Q and contains the points of Q with ∑ᵢ |xᵢ| ≤ n/4, or a slightly smaller copy of this set. Finally, we treat bodies that only touch a cube in prescribed places. If a body lies in B × [0,1]ᵐ, projects onto an arbitrary convex body B, and its fibers over the extreme points of B meet all j-dimensional faces of the cube, then 2ᵐ times as many directions as for B are enough for m ≥ 3j, and for large j already for m ≥ 2.6j. For bodies in a cube that meet all open edges but contain no vertex, the largest illumination number is 5 in dimension 3 and 72 in dimension 7. The conjecture remains open in general.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_hadwiger_illumination_near_cube/tree/main/lean (checked with Lean 4, lake comparator, and nanoda).

All main theorems of version 1 of the paper are formally verified in Lean 4: `50` compared statements in `Challenge.lean` (`50` unconditional and `0` conditional, using only Lean's three standard axioms, with no custom axioms, external results, assumed computer checks, or unproved steps of this paper's own proof) cover all `19` theorems and `4` corollaries (Theorems 1.1, 1.3, 6.1–6.4, 8.5, 10.1, 12.1–12.3, 17.1, 17.3, 17.4, 17.6, and 23.1–23.4; Corollaries 1.2, 8.4, 10.3, and 17.2) together with Proposition 5.1, the distance-tending-to-two examples, and Remark 14.2. See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact statements, module structure, and verification instructions.

Theorem numbers as in version 1 of the paper.

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hadwiger_illumination_near_cube/

## Contents

- `paper/hadwiger_illumination_near_cube_v1.pdf`: the paper (v1, 86 pages).
- `paper/hadwiger_illumination_near_cube_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization of all main results of version 1 (see [`lean/README.md`](lean/README.md)).
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`) and Lean formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hadwiger_illumination_near_cube/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hadwiger_illumination_near_cube/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 20:55:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982357** (`2026-12-30 21:09:58 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hadwiger_illumination_near_cube/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hadwiger_illumination_near_cube/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (666 files: lean/) | RFC 3161 (DigiCert): `2026-12-31 23:13:49 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982532** (`2026-12-31 23:32:37 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
