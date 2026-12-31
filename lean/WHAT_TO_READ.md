# Guide to the proofs

Theorem numbers follow [version 1 of the paper](https://doi.org/10.5281/zenodo.25807623). Start with [Challenge.lean](Challenge.lean) for the definitions and theorems in paper order. The [claim map](CLAIM_MAP.tsv) gives their qualified names. The library below [NearCube.lean](NearCube.lean) proves them. The seven statements in [Conclusions](NearCube/Conclusions.lean) put parts of a result together, including the existence and location of the thresholds.

The comment above each compared theorem gives its number in the paper, and the statement below it gives every hypothesis and the exact conclusion. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Objects and conventions

[Definitions](HadwigerChromatic/Defs.lean) uses a compact convex set with nonempty interior for a convex body. A direction is nonzero, and a positive step must land in the interior. The illumination number is the least size of a finite set of directions that together illuminate every point of the frontier. A parallelotope is an invertible affine image of the unit cube. We use Euclidean coordinate spaces and their products. Parts I and III use the cube [−1,1]^n, and Parts IV and V use the cube [0,1]^m. Part II uses [−1,1]^n for the affine images and also [0,1]^n for missing vertices. In Part III, reversing a direction converts the paper's subtraction convention to addition.

Distance from the cube is the Banach–Mazur distance of the paper, which allows translations of the inner cube. The set B_1 is the unit ball of the one-norm. The deficit of a body K in dimension n is 2^n − I(K). Its concentric scale is the supremum of the a > 0 for which some invertible affine image of K lies between [−a,a]^n and [−1,1]^n, so it is at most one, and a cube has scale one. In Part III the truncated cube is C(a) = {x in [−1,1]^m : Σ|x_i| ≤ am}, so a larger a keeps more of the cube and a ≥ 1 gives the whole cube. In Part IV the lists serve the compact convex subsets of [0,1]^m that meet every closed k-face. In Part V the bodies meet every open edge of [0,1]^m. The radii of a flat cut lie in (0,1], and at two adjacent cut vertices the two radii along their common edge add up to at most one.

Counts are natural numbers. A saving is often stated by adding it to the illumination number on the left of an inequality. This keeps the content even at an endpoint. The notation `∀ᶠ n in atTop` means that one threshold works for all sufficiently large n. Quantifiers after this phrase are uniform beyond that threshold. In particular the base dimension in Theorems 12.2 and 12.3 is unrestricted and can be zero.

## I. Distance from the cube

[MainNear](NearCube/MainNear.lean) proves the translated and concentric cases. [CompactFrame](NearCube/CompactFrame.lean) proves that the infimum in the distance is attained for every convex body in positive dimension. So Theorem 1.1 includes the endpoint 3/2. The proof improves a candidate frame when an extremal body would otherwise fail the equality criterion. [HalfHull](NearCube/HalfHull.lean) identifies the convex hull of the axial translates and proves the translate formulation of Theorem 1.3.

[FarHalfBound](NearCube/FarHalfBound.lean) gives the bound on inverse distance and uniform convergence in Proposition 5.1. [FarHalfExamples](NearCube/FarHalfExamples.lean) checks the two explicit bodies of the paper in `half_distance_examples` and deduces the compared existence statement for both symmetry choices. The examples lie in [−1,1]^n and contain [−1/2,1/2]^n + 0.316 B_1, so also the smaller set with 0.29 in Theorem 1.3.

## II. Missing corners and weighted caps

[Structure](NearCube/Structure.lean) obtains a common affine frame. [IntrinsicCounts](NearCube/IntrinsicCounts.lean) relates outside vertices to the independence number in the graph of the enclosing parallelotope. Edges in this graph are exposed segments. [CubeGraph](NearCube/CubeGraph.lean) and [VertexCoordinates](NearCube/VertexCoordinates.lean) identify them with single bit changes. [FrameFour](NearCube/FrameFour.lean) gives the explicit logarithmic estimate with constant 500 under the section's standing bound on missing vertices. [TransitionMain](NearCube/TransitionMain.lean) proves both upper bounds and attainment.

[CapMain](NearCube/CapMain.lean) works with the centrally symmetric convex bodies at distance exactly 1/(1−2p). It also treats the convex bodies with an affine image between [−1/√2,1/√2]^n and [−1,1]^n whose distance is at least 1/(1−2p) or whose concentric scale is at most 1−2p. The proof constructs witnesses directly. [SlabData](NearCube/SlabData.lean) proves in positive dimension that the least weighted count is attained. [CapFormula](NearCube/CapFormula.lean) gives the uniform estimate for large n and 0 < p ≤ (1−1/√2)/2, including the case ⌈np⌉ = 1 where the cap count is one. [CapFixed](NearCube/CapFixed.lean) compares the three minima with Hamming volume and the binary entropy expression, with logarithms to base 2, for fixed p.

## III. Truncation and universal lists

[RateMain](NearCube/RateMain.lean) bounds the size of the smallest list serving every convex body between C(a) and [−1,1]^m. The main calculation uses finite sampling and estimates on a mesh. It avoids assuming a continuous probability identity. [RateMinimum](NearCube/RateMinimum.lean) and [TiltRate](NearCube/TiltRate.lean) prove that the least list size and the maximum defining the rate are attained. The rate proof works for every a > 0, in particular throughout the paper's interval 0 < a < 1. [RateNoSigns](NearCube/RateNoSigns.lean) shows that 2^m directions do not suffice for C(1/4) when m ≥ 5.

[GapExact](NearCube/GapExact.lean) counts proper vertex fibers. [GapRobust](NearCube/GapRobust.lean) counts the vertex fibers at maximum-norm distance at least T from some vertex of [−1,1]^m. [GapDistance](NearCube/GapDistance.lean) relates the coordinate test to the infimum distance in the maximum norm. With the exact core, equality forces the full product. With a shrunken core, equality characterizes parallelotopes.

## IV. Face contacts

[FaceMain](NearCube/FaceMain.lean) establishes the product bound for m ≥ 3k and the strict planar corollary. The ordinary signs and their perturbation at equality are in [FaceBound](NearCube/FaceBound.lean) and [ThreeK](NearCube/ThreeK.lean). The parity list at m = 3k is proved for k ≥ 2, as in the paper. The case m = 3 and k = 1 has its own product proof in [ThreeLift](NearCube/ThreeLift.lean).

[ShortFinite](NearCube/ShortFinite.lean) proves the finite sufficient condition. [ShortMain](NearCube/ShortMain.lean) proves the asymptotic conclusion for every fixed ratio above the unique root between 5/2 and 13/5. [TrialRatio](NearCube/TrialRatio.lean) and [TrialMain](NearCube/TrialMain.lean) give finite obstructions to a single fixed list. These obstructions concern the list chosen before the body is known.

[SavingBounds](NearCube/SavingBounds.lean) and [OppositeMain](NearCube/OppositeMain.lean) give local savings and their sum over vertex fibers with disjoint omissions at adjacent base vertices. [PrismMain](NearCube/PrismMain.lean) handles the four rigidity ranges. At the endpoint m = 3k with k ≥ 2, Theorem 17.6 and its proof here assume k ≥ 31 or the finite condition of Theorem 17.3(a). For closed edges, the case m = 3 uses [ClosedPrism](NearCube/ClosedPrism.lean) directly, and m ≥ 4 uses the savings above 3k. Davis's projection theorem (Proposition 18.6) is not assumed.

## V. Open edges and flat cuts

The Lean parameter m is the paper's D in this part. [OpenFiber](NearCube/OpenFiber.lean) constructs directions for the retained vertices when every retained vertex has a retained neighbor. [OpenMain](NearCube/OpenMain.lean) handles independent omissions over an affine cube base. [CodeMain](NearCube/CodeMain.lean) gives the admissible pairs, attained maxima and the uniform asymptotic corrections. [ColorLimit](NearCube/ColorLimit.lean) proves the binary packing and covering limits used in the asymptotics (Proposition 26.3).

[PerfectClaims](NearCube/PerfectClaims.lean) treats a missing parity and the improvement with all opposite vertices present. In the product case the chosen parities alternate along base edges. [PerfectMain](NearCube/PerfectMain.lean) gives sharp values five and seventy-two with examples in dimensions three and seven. The examples have contacts containing the middle half of each edge.

[FlatGeneral](NearCube/FlatGeneral.lean) counts the savings from unequal cuts using an independent set and the penalty for forced vertices and pairs. [FlatIndependent](NearCube/FlatIndependent.lean) specializes to independent cuts. [CodeFull](NearCube/CodeFull.lean) and [FlatRange](NearCube/FlatRange.lean) treat cuts at every corner with radii strictly between zero and one half.

## Sources and verification

The [earlier formalization](https://github.com/david44hello/paper_hadwiger_illumination_projections/commit/28b3d26fbc0d3e4075e6338bc63b33c4c827600e) for [the paper on line projections](https://doi.org/10.5281/zenodo.25767553) supplies the basic geometry of illumination, affine transport, parallelotopes and the planar theorem. The relevant results appear in the reduced [geometry library](HadwigerChromatic/Core/), including `levi_planar_illumination` in [PlanarCross](HadwigerChromatic/Core/PlanarCross.lean). The cube adjacency proof adapts the earlier argument in `HadwigerChromatic/ThreeDim/ClosedCapTower.lean`. These proofs are included here. The geometry library is shared with a paper on graph coloring and illumination. The five comments in `HadwigerChromatic/Core` that mention Lemma 2.1 and 10.1 use the numbers of that paper. Mathlib provides results on finite-dimensional convexity, compactness, separation, affine and linear maps, volume, calculus, finite sums, binomial coefficients and limits.

The solution and the independent specification use the same mathematical definitions. [PrintAxioms.lean](PrintAxioms.lean) prints the 50 target types and their axioms. Only propositional extensionality, classical choice and quotient soundness are permitted. Comparator checks each solution against its independently elaborated statement. NanoDa checks the exported proof terms. The bundled and standalone versions are two runs of the same checker. See the [verification commands](README.md#how-to-verify).

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).
