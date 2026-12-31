-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.RobustGrid
public import NearCube.FairArray

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

def advance (r : ℝ) (x z : Euc m) := (1+r/8) • x - (r/8) • z

def bitDrop (r L : ℝ) := r/8 * (Real.exp (-L)/2 * (r/2))

def stepDrop (r L : ℝ) := r/8 * bitDrop r L

def potential (r : ℝ) (x : Euc m) := ∑ i, max 0 (|x i| - r/8)

theorem advance_drop_pos (hr : 0 < r) (L : ℝ) : 0 < stepDrop r L := by
  unfold stepDrop bitDrop; positivity

theorem side_outward {y : Mesh N} {b : ℝ} (hN : 0 < N) (ht : 0 ≤ t) (hu : t ≤ L)
    (hb : 0 ≤ b) (hy : b ≤ meshLevel y) :
    ∃ s : ℝ, sideMean t y = meshSign y.1 * s ∧ b ≤ s ∧ s ≤ 1 ∧
      (0 < b → meshLevel y ≤ 1-r/2 → Real.exp (-L)/2 * (r/2) ≤ s-b) := by
  by_cases hz : y.2.val = 0
  · have he : meshLevel y = 0 := by simp [meshLevel,hz]
    exact ⟨0,by rw [side_mean_zero hN ht hz,mul_zero],by linarith,zero_le_one,fun h => by linarith⟩
  have he := side_mean_eq hN ht hz
  have hc := mismatch_chord ht (mesh_level_mem hN y)
  refine ⟨1 - 2*mismatch t (meshLevel y),he,?_,?_,?_⟩
  · have hh := (mesh_level_mem hN y).2
    nlinarith [Real.exp_pos (-t)]
  · have hh := side_mean_bound hN ht y
    rw [he,abs_mul,mesh_sign_abs,one_mul] at hh
    exact (abs_le.mp hh).2
  intro _ h1
  have hh := (mesh_level_mem hN y).2
  have ht' := Real.exp_le_exp.mpr (neg_le_neg hu)
  linarith [mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-L)).le]

theorem advance_entry (hN : 0 < N) (hr : 0 < r) (ht : 0 ≤ t) (hu : t ≤ L)
    (hy : gridSafe r x Y (activeBits r x)) (hm : ∀ i, |x i| ≤ meshLevel (Y i)) (i : Fin m) :
    let b := |advance r x (sidePoint t Y) i|
    b ≤ max (r/8) |x i| ∧
    (i ∈ middleBits r x → r/8 ≤ b ∧ b + bitDrop r L ≤ |x i|) := by
  obtain ⟨s,hs,h1,h2,h3⟩ := side_outward (r := r) hN ht hu (abs_nonneg _) (hm i)
  have he : |advance r x (sidePoint t Y) i| = abs (|x i| - r/8*(s - |x i|)) := by
    change |(1+r/8)*x i - r/8 * sideMean t (Y i)| = _
    conv_lhs => rw [hy.2.2.2.1 i,hs]
    rw [show (1+r/8)*(meshSign (Y i).1 * |x i|) - r/8 * (meshSign (Y i).1*s) =
      meshSign (Y i).1 * (|x i| - r/8*(s - |x i|)) by ring,abs_mul,mesh_sign_abs,one_mul]
  dsimp only
  rw [he]
  have hp := abs_nonneg (x i)
  constructor
  · rw [abs_le]
    constructor
    · apply le_trans (neg_le_neg (le_max_left _ _)); nlinarith
    exact le_trans (by nlinarith : _ ≤ |x i|) (le_max_right _ _)
  intro hi
  obtain ⟨ha,hb⟩ := in_middle.mp hi
  have hd := h3 (by linarith) (hy.2.1 i (in_active.mpr ha))
  rw [abs_of_nonneg (by nlinarith : 0 ≤ |x i| - r/8*(s - |x i|))]
  unfold bitDrop
  constructor <;> nlinarith

end NearCube
