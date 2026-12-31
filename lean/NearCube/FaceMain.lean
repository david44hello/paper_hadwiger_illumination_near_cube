-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ThreeLift
public import NearCube.ThreeK

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k d : ℕ}

/-- Theorem 17.1, with the ordinary list in diagonal_universal, and the
parity perturbation in three_k_parity. -/
theorem all_three (hd : 1 ≤ d) (hk : 1 ≤ k) (hm : 3*k ≤ m)
    {B : Set (Euc d)} {K : Set (Euc d × Euc m)} (h : faceHyp k B K) :
    illuminationNumber K ≤ 2^m * illuminationNumber B := by
  rcases hm.eq_or_lt with he | ht
  · by_cases h2 : 2 ≤ k
    · exact product_equal hd h2 he.symm h
    have hk' : k = 1 := by omega
    have hm' : m = 3 := by omega
    subst k m
    exact three_prism hd h
  exact above_three hd hk ht h

/-- Corollary 17.2. -/
theorem planar_three (hk : 1 ≤ k) (hm : 3*k ≤ m)
    {B : Set (Euc 2)} {K : Set (Euc 2 × Euc m)} (h : faceHyp k B K)
    (hp : ¬ IsParallelotope B) :
    illuminationNumber K ≤ 3*2^m ∧ 3*2^m < 2^(m+2) :=
  planar_of_product_bound h.1 hp (all_three (by decide) hk hm h)

end NearCube
