-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FairSelect
public import NearCube.RateRounding

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

def activeBits (r : ℝ) (x : Euc m) :=
  Finset.univ.filter fun i => |x i| ≤ 1-r

def lowBits (r : ℝ) (x : Euc m) :=
  Finset.univ.filter fun i => |x i| ≤ r/4

def middleBits (r : ℝ) (x : Euc m) :=
  activeBits r x \ lowBits r x

def nearestWord (x : Euc m) : Word m := fun i => decide (0 ≤ x i)

theorem nearest_entry (x : Euc m) (i : Fin m) :
    x i = meshSign (nearestWord x i) * |x i| := (mesh_orientation (x i)).symm

@[simp] theorem in_active : i ∈ activeBits r x ↔ |x i| ≤ 1-r := by simp [activeBits]

@[simp] theorem in_low : i ∈ lowBits r x ↔ |x i| ≤ r/4 := by simp [lowBits]

@[simp] theorem in_middle : i ∈ middleBits r x ↔ |x i| ≤ 1-r ∧ r/4 < |x i| := by
  simp [middleBits,not_le]

def manyBits (r : ℝ) (x : Euc m) : Prop := (m:ℝ)/20 ≤ (activeBits r x).card

def fewMiddle (r : ℝ) (x : Euc m) : Prop := ((middleBits r x).card:ℝ) ≤ r/8*m

def gridSafe (r : ℝ) (x : Euc m) (Y : Fin m → Mesh N) (H : Finset (Fin m)) : Prop :=
  (m:ℝ)/25 ≤ H.card ∧
  (∀ i ∈ H, meshLevel (Y i) ≤ 1-r/2) ∧
  (∑ i, |x i - meshValue (Y i)|) ≤ 2*r*m ∧
  (∀ i, x i = meshSign (Y i).1 * |x i|) ∧
  (∀ i, |x i| ≤ r/4 ∨ |x i| ≤ meshLevel (Y i)) ∧
  ∀ i ∉ activeBits r x, meshLevel (Y i) = 1

theorem grid_rich (hN : 0 < N) (hr : 0 < r) (hy : gridSafe r x Y H) :
    richGrid r Y := by
  have hl : r/50*m ≤ (H.card:ℝ) * (r/2) := by
    linarith [mul_le_mul_of_nonneg_right hy.1 hr.le]
  refine hl.trans ?_
  rw [show (H.card:ℝ) * (r/2) = ∑ _i ∈ H, r/2 by rw [Finset.sum_const,nsmul_eq_mul]]
  unfold signCost
  refine le_trans (Finset.sum_le_sum (s := H) (fun i hi =>
    show r/2 ≤ 1 - meshLevel (Y i) by linarith [hy.2.1 i hi])) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
    sub_nonneg.mpr (mesh_level_mem hN _).2

end NearCube
