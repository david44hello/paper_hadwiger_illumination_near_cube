-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ExceptionTilt
public import NearCube.ExceptionTube

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

variable {x : Euc n} {b : ℕ} {δ : ℝ}

/-- Lemma 8.6 in arbitrary cube orientation. The special label need only be
retained in the list, and the other labels allow one extra shortened bit. -/
theorem frame_exception (hn : 1 ≤ n) (h : IsConvexBody K) (ho : K ⊆ unitCube n)
    (hl : smallLoss K b) (hs : B ⊆ absent K) (hb : separated 2 B)
    (hc : c ∉ B) (hj : clearAt c B (absent K) j)
    (hd : ∀ w ∉ B, w ≠ c → (flipsInto w B).card + 1 ≤ b) :
    illuminationNumber K + B.card ≤ 2^n := by
  obtain ⟨d,hzone⟩ := zone_tilt h ho hl hs hj
  obtain ⟨δ,hδ,hδ',hlight⟩ := regular_tube h hs hb hzone
  let A := insert c B
  let D := fun w => light w (flipsInto w A) δ
  let V := insert d (Aᶜ.image D)
  have hj' (w) (hw : w ∉ A) : (flipsInto w A).card ≤ b := by
    have hn' : w ≠ c ∧ w ∉ B := by simpa [A] using hw
    have hu : A ∩ flipSet w ⊆ insert c (B ∩ flipSet w) := by
      intro v hv
      obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hv
      rcases Finset.mem_insert.mp h1 with h|h
      · exact Finset.mem_insert.mpr (Or.inl h)
      exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨h,h2⟩)
    have hh := hd w hn'.2 hn'.1
    rw [into_count] at hh ⊢
    exact (Finset.card_le_card hu).trans ((Finset.card_insert_le _ _).trans hh)
  have hv : IlluminatesSet K V (frontier K) := by
    intro x hx
    rcases hlight x hx with h'|h'
    · exact ⟨d,Finset.mem_insert_self _ _,h'⟩
    obtain ⟨v,hv⟩ := nearest_exists (ho (h.frontier_subset hx))
    obtain ⟨w,hw,hh⟩ := h' v
    exact ⟨D w,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hw)),
      small_loss_serves hn h ho hl δ hδ hδ' x hx v hv w _ (hj' w hw) hh⟩
  have hcard := (minLights_le_of_illuminatesSet hv).trans (Finset.card_insert_le _ _)
  have he : Aᶜ.card + A.card = 2^n := by
    rw [Finset.card_compl,Nat.sub_add_cancel (Finset.card_le_univ _)]
    simp [Word]
  have ha : A.card = B.card+1 := Finset.card_insert_of_notMem hc
  have he' : illuminationNumber K ≤ Aᶜ.card + 1 :=
    hcard.trans (Nat.add_le_add Finset.card_image_le (le_refl _))
  omega

end NearCube
