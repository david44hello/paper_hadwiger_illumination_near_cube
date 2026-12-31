-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.FrameData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private lemma frame_maximum (S : Finset (Word n)) :
    ∃ B ⊆ S, separated 2 B ∧ maxSeparated 2 S ≤ B.card := by
  let T := S.powerset.filter (separated 2)
  have hT : T.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.empty_subset S), ?_⟩⟩
    simp [separated]
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image T Finset.card hT
  obtain ⟨hsub, hsep⟩ := Finset.mem_filter.mp hB
  refine ⟨B, Finset.mem_powerset.mp hsub, hsep, ?_⟩
  change T.sup Finset.card ≤ B.card
  exact Finset.sup_le hmax

private abbrev FramePalette (t : ℕ) := Fin t → ZMod 2

section
variable (t : ℕ)

private lemma framePalette_card : Fintype.card (FramePalette t) = (2^t) := by
  simp [FramePalette, Fintype.card_fun, ZMod.card]

private def frameEquiv : Fin (2^t) ≃ (FramePalette t) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, framePalette_card])

private def frameLabel (i : Fin n) : (FramePalette t) :=
  frameEquiv t ⟨i.val % (2^t), Nat.mod_lt _ (by positivity)⟩

private def frameColor (w : Word n) : (FramePalette t) :=
  ∑ i, if w i then frameLabel t i else 0

private lemma frame_double (c : (FramePalette t)) : c + c = 0 := by
  have h (a : ZMod 2) : a + a = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  funext j
  exact h (c j)

private lemma frameColor_flip (w : Word n) (i : Fin n) :
    frameColor t (flipAt w i) = frameColor t w + frameLabel t i := by
  have h (j : Fin n) :
      (if flipAt w i j then frameLabel t j else 0) =
        (if w j then frameLabel t j else 0) +
          (if j = i then frameLabel t i else 0) := by
    by_cases hji : j = i
    · subst j
      cases hi : w i <;> simp [flipAt, hi, frame_double]
    · simp [flipAt, Function.update_of_ne hji, hji]
  unfold frameColor
  simp only [h, Finset.sum_add_distrib]
  simp

private lemma frameLabel_mod {i j : Fin n} (h : frameLabel t i = frameLabel t j) :
    i.val % (2^t) = j.val % (2^t) := by
  unfold frameLabel at h
  exact congrArg Fin.val ((frameEquiv t).injective h)

private lemma frame_degree (B : Finset (Word n)) (c : (FramePalette t))
    (hB : ∀ v ∈ B, frameColor t v = c) (w : Word n) :
    (flipsInto w B).card ≤ (n+(2^t-1))/(2^t) := by
  have hcol (i : Fin n) (hi : i ∈ flipsInto w B) :
      frameColor t w + frameLabel t i = c := by
    rw [← frameColor_flip]
    exact hB _ (Finset.mem_filter.mp hi).2
  calc
    (flipsInto w B).card ≤ (Finset.range ((n+(2^t-1))/(2^t))).card := by
      apply Finset.card_le_card_of_injOn (fun i : Fin n => i.val / (2^t))
      · intro i _
        apply Finset.mem_range.mpr
        change i.val / (2^t) < (n+(2^t-1))/(2^t)
        have hd : 0 < (2:ℕ)^t := by positivity
        have hdn : i.val + 2^t ≤ n+(2^t-1) := by omega
        have h : (i.val + 2^t) / 2^t ≤ (n+(2^t-1))/2^t := Nat.div_le_div_right hdn
        rw [Nat.add_div_right _ hd] at h
        exact h
      · intro i hi j hj hij
        have he : frameLabel t i = frameLabel t j :=
          add_left_cancel ((hcol i hi).trans (hcol j hj).symm)
        have hm := frameLabel_mod t he
        change i.val / (2^t) = j.val / (2^t) at hij
        apply Fin.ext
        have h1 := Nat.mod_add_div i.val (2^t)
        have h2 := Nat.mod_add_div j.val (2^t)
        rw [hm,hij] at h1
        exact h1.symm.trans h2
    _ = (n+(2^t-1))/(2^t) := Finset.card_range _

private lemma frame_large_color (B : Finset (Word n)) :
    ∃ c : (FramePalette t), B.card ≤ (2^t) * (B.filter (fun v => frameColor t v = c)).card := by
  let part (d : (FramePalette t)) := B.filter (fun v => frameColor t v = d)
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image
    (Finset.univ : Finset (FramePalette t)) (fun d => (part d).card)
    Finset.univ_nonempty
  have hf (d : (FramePalette t)) :
      (part d).card = ∑ v ∈ B, if frameColor t v = d then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter]
    simp [part]
  refine ⟨c, ?_⟩
  change B.card ≤ (2^t) * (part c).card
  calc
    B.card = ∑ d : (FramePalette t), (part d).card := by
      simp only [hf]
      rw [Finset.sum_comm]
      simp
    _ ≤ ∑ _d : (FramePalette t), (part c).card := Finset.sum_le_sum hc
    _ = (2^t) * (part c).card := by
      rw [Finset.sum_const, Finset.card_univ, framePalette_card]
      simp [nsmul_eq_mul]

private theorem colors (S : Finset (Word n)) :
    ∃ A ⊆ S, separated 2 A ∧ maxSeparated 2 S ≤ (2^t)*A.card ∧
      ∀ w : Word n, (flipsInto w A).card ≤ (n+(2^t-1))/(2^t) := by
  obtain ⟨B, hBS, hsep, hcard⟩ := frame_maximum S
  obtain ⟨c, hc⟩ := frame_large_color t B
  let A := B.filter (fun v => frameColor t v = c)
  have hAB : A ⊆ B := Finset.filter_subset _ _
  refine ⟨A, fun _ hv => hBS (hAB hv), ?_, hcard.trans hc, ?_⟩
  · intro v hv u hu hne
    exact hsep v (hAB hv) u (hAB hu) hne
  · exact frame_degree t A c (fun _ hv => (Finset.mem_filter.mp hv).2)

end

theorem four_colors (S : Finset (Word n)) :
    ∃ A ⊆ S, separated 2 A ∧ maxSeparated 2 S ≤ 4*A.card ∧
      ∀ w : Word n, (flipsInto w A).card ≤ (n+3)/4 := by
  simpa using colors 2 S

theorem sixteen_colors (S : Finset (Word n)) :
    ∃ A ⊆ S, separated 2 A ∧ maxSeparated 2 S ≤ 16*A.card ∧
      ∀ w : Word n, (flipsInto w A).card ≤ (n+15)/16 := by
  simpa using colors 4 S

end NearCube
