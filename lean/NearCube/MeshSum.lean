-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

theorem decay_zero (N : ℕ) (t : ℝ) : decay N t 0 = 1 := by simp [decay]

theorem decay_last (hN : 0 < N) (t : ℝ) : decay N t N = Real.exp (-t) := by
  have h : (N:ℝ) ≠ 0 := by positivity
  simp [decay,h]

theorem raw_cell_sum (N : ℕ) (t : ℝ) (k i : ℕ) :
    ∑ j ∈ Finset.range i, rawCell N t (k+j) = decay N t k - decay N t (k+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ,ih,rawCell,Nat.add_succ,Nat.succ_eq_add_one]
    ring

theorem match_sum (hk : k ≤ N) (t : ℝ) :
    (∑ i ∈ Finset.range N, rawCell N t (if i < k then k-(i+1) else i-k)) =
      (1 - decay N t k) + (1 - decay N t (N-k)) := by
  have h (s : ℕ) : ∑ i ∈ Finset.range s, rawCell N t i = 1 - decay N t s := by
    simpa only [zero_add,decay_zero] using raw_cell_sum N t 0 s
  let F := fun i => rawCell N t (if i < k then k-(i+1) else i-k)
  have he : ∑ i ∈ Finset.range N, F i =
      (∑ i ∈ Finset.range k, F i) + ∑ j ∈ Finset.range (N-k), F (k+j) :=
    by simpa only [Nat.add_sub_of_le hk] using Finset.sum_range_add F k (N-k)
  rw [he,← h k,← h (N-k),← Finset.sum_range_reflect (rawCell N t) k]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    unfold F
    rw [ite_eq_left (Finset.mem_range.mp hi),show k-(i+1) = k-1-i by omega]
  apply Finset.sum_congr rfl
  intro i _
  simp [F]

theorem mismatch_sum (hk : k ≤ N) (t : ℝ) :
    (∑ i ∈ Finset.range N, if i < N-k then rawCell N t (k+i) else 0) =
      decay N t k - decay N t N := by
  rw [← Finset.sum_filter]
  have he : (Finset.range N).filter (fun i => i < N-k) = Finset.range (N-k) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [he,raw_cell_sum,Nat.add_sub_of_le hk]

theorem mesh_split_sum (f : Fin (N+1) → ℝ) (g : ℕ → ℝ)
    (h : ∀ i : Fin (N+1), i.val < N → f i = g i.val) :
    ∑ i, f i = (∑ i ∈ Finset.range N, g i) + f (Fin.last N) := by
  rw [Fin.sum_univ_castSucc,← Fin.sum_univ_eq_sum_range g]
  exact congrArg (· + f (Fin.last N)) (Finset.sum_congr rfl fun i _ => h i.castSucc i.isLt)

theorem mesh_bool_sum (f : Mesh N → ℝ) (p : Bool) :
    ∑ v, f v = (∑ i, f (p,i)) + ∑ i, f (!p,i) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  cases p <;> simp [add_comm]

end NearCube
