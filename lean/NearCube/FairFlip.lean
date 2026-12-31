-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FairSplit
public import NearCube.CodeData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F G : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y : Fin m → Mesh N} {w u : Word m} {S : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {P : Word m → ℝ} {c : Bool} {r t T ε η β : ℝ}

def badPair (S : Finset (Word m)) (w : Word m) (i : Fin m) : ℝ :=
  (if w ∈ S then 1 else 0) + if flipAt w i ∈ S then 1 else 0

theorem bad_nonneg (S : Finset (Word m)) (w : Word m) (i : Fin m) :
    0 ≤ badPair S w i := by unfold badPair;split_ifs <;> norm_num

theorem side_flip_le (hN : 0 < N) (ht : 0 ≤ t) (hy : ∀ p, η ≤ fairSide t (Y i) p)
    (w : Word m) : η * sideLaw t Y w ≤ sideLaw t Y (flipAt w i) := by
  unfold sideLaw arrayMass
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => fairSide t (Y j) (flipAt w i j)) (Finset.mem_univ i)]
  have he : (∏ j ∈ Finset.univ.erase i, fairSide t (Y j) (flipAt w i j)) =
      ∏ j ∈ Finset.univ.erase i, fairSide t (Y j) (w j) := by
    exact Finset.prod_congr rfl fun j hj => by simp [flipAt,(Finset.mem_erase.mp hj).1]
  rw [he,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => fair_side_nonneg ht _ _)
  have h1 : fairSide t (Y i) (w i) ≤ 1 := by
    linarith [fair_side_sum hN ht (Y i) (w i),fair_side_nonneg ht (Y i) (!w i)]
  exact (mul_le_mul_of_nonneg_right (hy (flipAt w i i)) (fair_side_nonneg ht _ _)).trans
    (mul_le_of_le_one_right (fair_side_nonneg ht _ _) h1)

theorem side_bad_pair (hN : 0 < N) (ht : 0 ≤ t) (hη : 0 < η)
    (hy : ∀ p, η ≤ fairSide t (Y i) p) (hs : sideEvent t Y S ≤ β) :
    (∑ w, sideLaw t Y w * badPair S w i) ≤ β + β/η := by
  simp only [badPair,mul_add,Finset.sum_add_distrib,mul_ite,mul_one,mul_zero]
  refine add_le_add hs ((le_div_iff₀ hη).mpr ?_)
  rw [Finset.sum_mul]
  have he := Equiv.sum_comp (bitFlip i) (fun w => if w ∈ S then sideLaw t Y w else 0)
  apply le_trans _ (he.le.trans hs)
  refine Finset.sum_le_sum fun w _ => ?_
  change _ ≤ if flipAt w i ∈ S then sideLaw t Y (flipAt w i) else 0
  split
  · rw [mul_comm];exact side_flip_le hN ht hy w
  rw [zero_mul]

end NearCube
