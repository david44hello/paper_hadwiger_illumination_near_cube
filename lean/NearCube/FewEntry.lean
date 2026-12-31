-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.RobustGrid
public import NearCube.FairFace

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

theorem few_entry (hr : 0 < r) (hu : r ≤ 0.005) (hx : x ∈ Q m)
    (hw : ∀ i, r/4 < |x i| → x i = meshSign (w i) * |x i|)
    (hq : ∀ i, |q i - signedVertex w i| ≤ 0.003) (i : Fin m) :
    let b := |x i - 0.48 * signedVertex (rotateSmall x w) i - 0.48 * q i|
    b ≤ 0.505 ∧ b ≤ 0.045 + (if i ∈ middleBits r x then 1 else 0) := by
  have hi : |x i| ≤ 1 := by simpa using hx i
  have hq' := abs_le.mp (hq i)
  change -0.003 ≤ q i - meshSign (w i) ∧ q i - meshSign (w i) ≤ 0.003 at hq'
  have hp := abs_le.mp (le_refl |x i|)
  change |x i - 0.48 * meshSign (rotateSmall x w i) - 0.48 * q i| ≤ 0.505 ∧ _
  by_cases h : |x i| < 1/2
  · have he : meshSign (rotateSmall x w i) = -meshSign (w i) := by
      rw [rotateSmall,ite_eq_left h]
      cases w i <;> norm_num [meshSign]
    have h1 : |x i - 0.48 * meshSign (rotateSmall x w i) - 0.48 * q i| ≤
        |x i| + 0.002 := by rw [he,abs_le];constructor <;> linarith
    refine ⟨h1.trans (by linarith),h1.trans ?_⟩
    split
    · linarith
    rename_i hn
    have hh : |x i| ≤ r/4 := le_of_not_gt (fun hh => hn (in_middle.mpr ⟨by linarith,hh⟩))
    linarith
  have hw' := hw i (by linarith)
  have he : meshSign (rotateSmall x w i) = meshSign (w i) := by rw [rotateSmall,ite_eq_right h]
  have h2 : |x i - 0.48 * meshSign (rotateSmall x w i) - 0.48 * q i| ≤ 0.505 := by
    rw [he,abs_le]
    cases h2 : w i <;> norm_num [h2,meshSign] at hw' hq' ⊢ <;> constructor <;> linarith
  refine ⟨h2,?_⟩
  split
  · exact h2.trans (by norm_num)
  rename_i hn
  have hh : 1-r < |x i| := lt_of_not_ge (fun hh => hn (in_middle.mpr ⟨hh,by linarith⟩))
  have hp' : 0.955 ≤ |x i| := by linarith
  change |x i - 0.48 * meshSign (rotateSmall x w i) - 0.48 * q i| ≤ _
  rw [he,abs_le]
  cases h2 : w i <;> norm_num [h2,meshSign] at hw' hq' ⊢ <;> constructor <;> linarith

end NearCube
