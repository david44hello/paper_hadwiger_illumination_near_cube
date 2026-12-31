-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshSum

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

theorem raw_match (y : Mesh N) (t : ℝ) :
    (∑ i, rawTilt t y (y.1,i)) = 2 - decay N t y.2.val := by
  let k := y.2.val
  have hk : k ≤ N := Nat.le_of_lt_succ y.2.isLt
  let g := fun i => rawCell N t (if i < k then k-(i+1) else i-k)
  have he (i : Fin (N+1)) (hi : i.val < N) : rawTilt t y (y.1,i) = g i.val := by
    simp [rawTilt,meshAllows,meshIndex,hi.ne,g,k]
  rw [mesh_split_sum _ g he]
  have ht : rawTilt t y (y.1,Fin.last N) = decay N t (N-k) := by simp [k,rawTilt,meshAllows]
  rw [ht]
  unfold g
  rw [match_sum hk]
  change _ = 2 - decay N t k
  ring

theorem raw_mismatch (y : Mesh N) (t : ℝ) :
    (∑ i, rawTilt t y (!y.1,i)) = decay N t y.2.val - decay N t N := by
  let k := y.2.val
  have hk : k ≤ N := Nat.le_of_lt_succ y.2.isLt
  let g := fun i => if i < N-k then rawCell N t (k+i) else 0
  have he (i : Fin (N+1)) (hi : i.val < N) : rawTilt t y (!y.1,i) = g i.val := by
    simp [rawTilt,meshAllows,meshIndex,hi.ne,g,k]
  rw [mesh_split_sum _ g he]
  have ht : rawTilt t y (!y.1,Fin.last N) = 0 := by
    simp [rawTilt,meshAllows,Nat.sub_le]
  rw [ht,add_zero]
  exact mismatch_sum hk t

theorem raw_base_side (hN : 0 < N) (p : Bool) (t : ℝ) :
    (∑ i, rawBase t ((p,i) : Mesh N)) = 1+t := by
  have he (i : Fin (N+1)) (hi : i.val < N) : rawBase t (p,i) = t/N := by
    simp [rawBase,hi.ne]
  rw [mesh_split_sum _ (fun _ => t/N) he,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have h : (N:ℝ) ≠ 0 := by positivity
  simp [rawBase,mul_div_cancel₀ _ h,add_comm]

theorem mesh_base_sum (hN : 0 < N) (ht : 0 ≤ t) : ∑ v : Mesh N, meshBase t v = 1 := by
  unfold meshBase
  rw [← Finset.sum_div,mesh_bool_sum _ true,raw_base_side hN,raw_base_side hN,
    div_eq_iff (by positivity)]
  ring

theorem mesh_tilt_sum (hN : 0 < N) (ht : 0 ≤ t) (y : Mesh N) :
    ∑ v, meshTilt t y v = 1 := by
  have hp := lt_of_lt_of_le zero_lt_one (mesh_den ht)
  unfold meshTilt
  rw [← Finset.sum_div,mesh_bool_sum _ y.1,raw_match,raw_mismatch,decay_last hN,div_eq_iff hp.ne']
  ring

end NearCube
