-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SavingBudget

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {x y z : Euc m} {δ η : ℝ} {u : Fin m → ℝ}

variable {t ε γ ρ : ℝ} {F Z : Set (Euc m)}

theorem depth_neighbor (hk : 1 ≤ k) (hm : 3*k < m) (hy : y ∈ unitCube m)
    (hH : H.card = k) (hbin : ∀ i ∉ H, y i = 0 ∨ y i = 1) (ha : A.card ≤ m-3*k)
    (ht : (∀ i, endpointDist (y i) ≤ 1/4) ∨ ∃ i ∈ A, 1/4 ≤ endpointDist (y i)) :
    (k:ℝ) + 1/4 ≤ freeDepth y A := by
  have h3 : 3*(k:ℝ)+A.card ≤ m := by exact_mod_cast (show 3*k + A.card ≤ m by omega)
  have h4 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp (i) (_ : i ∈ A) : 0 ≤ endpointDist (y i) :=
    le_min (hy i).1 (sub_nonneg.mpr (hy i).2)
  rw [depth_sum]
  rcases ht with ht|⟨i,hi,hl⟩
  · linarith [endpoint_sum hH hbin ht,Finset.sum_nonneg hp]
  have hs := Finset.single_le_sum hp hi
  linarith [endpoint_sum hH hbin (fun i => endpoint_half (y i))]

theorem few_of_three (hm : 3*k < m) (hd : separated 3 D) : fewNeighbors k D := by
  refine ⟨fun v hv w hw hn => le_trans (by decide : 2 ≤ 3) (hd v hv w hw hn),?_⟩
  intro v hv
  apply le_trans (b := 1) _ (by omega)
  refine Finset.card_le_one.mpr ?_
  intro i hi j hj
  by_contra hn
  have hh := hd _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2 ((flip_bit_inj v).ne hn)
  have h1 := hammingDist_triangle (flipAt v i) v (flipAt v j)
  rw [hammingDist_comm (flipAt v i) v,hamming_flip,hamming_flip] at h1
  omega

end NearCube
