-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PatchData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K X : Set (Euc n)} {w : Word n} {i j : Fin n}
  {G : Finset (Word n)} {p : Word n → Euc n} {γ β η q : ℝ} {f : Coords n}

private def layerWord (i : Fin n) (u : Coords n) (J : Finset (Fin n)) : Word n :=
  fun l => if l = i then true else
    if l ∈ J then !(decide (0 ≤ u l)) else decide (0 ≤ u l)

private def layerDecode (i : Fin n) (u : Coords n) (v : Word n) : Finset (Fin n) :=
  (Finset.univ.erase i).filter fun l => v l ≠ decide (0 ≤ u l)

private lemma layer_decode (i : Fin n) (u : Coords n) {J : Finset (Fin n)}
    (hJ : J ⊆ Finset.univ.erase i) (v : Word n)
    (hv : ∀ l, l ≠ i → v l = layerWord i u J l) :
    layerDecode i u v = J := by
  apply Finset.ext
  intro l
  rw [layerDecode, Finset.mem_filter]
  by_cases hl : l = i
  · subst l
    have hi : i ∉ J := fun h => (Finset.mem_erase.mp (hJ h)).1 rfl
    simp [hi]
  · rw [hv l hl]
    by_cases hs : 0 ≤ u l <;> by_cases hj : l ∈ J <;>
      simp [layerWord, hl, hs, hj]

private lemma layer_pair (i : Fin n) (u : Coords n) {J : Finset (Fin n)}
    (hJ : J ⊆ Finset.univ.erase i)
    (hfree : J ∉ Gᶜ.image (layerDecode i u)) :
    layerWord i u J ∈ pairs G i := by
  have inside (v : Word n) (hv : ∀ l, l ≠ i → v l = layerWord i u J l) :
      v ∈ G := by
    by_contra hvG
    apply hfree
    exact Finset.mem_image.mpr
      ⟨v, Finset.mem_compl.mpr hvG, layer_decode i u hJ v hv⟩
  unfold pairs
  refine Finset.mem_filter.mpr ⟨inside _ (fun _ _ => rfl), ?_, inside _ ?_⟩
  · simp [layerWord]
  · intro l hl
    simp [flipAt, hl]

private lemma layer_product (i : Fin n) (u : Coords n) (J : Finset (Fin n))
    (l : Fin n) (hl : l ≠ i) :
    u l * signedVertex (layerWord i u J) l =
      |u l| - 2 * (if l ∈ J then |u l| else 0) := by
  change u l * (if layerWord i u J l then (1 : ℝ) else -1) = _
  by_cases hs : 0 ≤ u l
  · by_cases hj : l ∈ J <;>
      simp [layerWord, hl, hj, hs, abs_of_nonneg hs] <;> ring
  · by_cases hj : l ∈ J <;>
      simp [layerWord, hl, hj, hs, abs_of_neg (lt_of_not_ge hs)] <;> ring

private lemma layer_form (i : Fin n) (u : Coords n) (hu : u i = 0)
    {J : Finset (Fin n)} (hJ : J ⊆ Finset.univ.erase i) :
    form u (signedVertex (layerWord i u J)) =
      offNorm i u - 2 * ∑ l ∈ J, |u l| := by
  have hf : (Finset.univ.erase i).filter (fun l => l ∈ J) = J := by
    apply Finset.ext
    intro l
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hJ h, h⟩⟩
  rw [form_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    hu, zero_mul, add_zero]
  calc
    _ = ∑ l ∈ Finset.univ.erase i,
          (|u l| - 2 * (if l ∈ J then |u l| else 0)) := by
      apply Finset.sum_congr rfl
      intro l hl
      exact layer_product i u J l (Finset.mem_erase.mp hl).1
    _ = _ := by
      rw [offNorm, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_filter, hf]

theorem norm_signs (hn : 2 ≤ n) (i : Fin n) {r : ℕ} (hr : r ≤ n-1)
    (hcount : (n-1) * Gᶜ.card < Nat.choose (n-1) r)
    (hb : (β:ℝ) * (n-1:ℕ) ≤ ((n-1:ℕ):ℝ) - 2*r)
    (hlayer : ∀ (O : Finset (Fin n)), 0 < O.card → ∀ s : ℕ, s ≤ O.card →
      ∀ a : Fin n → ℝ, Nat.choose O.card s ≤ O.card * ((O.powersetCard s).filter
        (fun J => (O.card:ℝ) * (∑ l ∈ J, a l) ≤ s * ∑ l ∈ O, a l)).card) :
    normsRows G i β := by
  intro u hu
  let O : Finset (Fin n) := Finset.univ.erase i
  have hsize : O.card = n - 1 := by
    unfold O
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  have hpos : 0 < O.card := by omega
  have hrO : r ≤ O.card := by omega
  let good := (O.powersetCard r).filter fun J =>
    (O.card : ℝ) * (∑ l ∈ J, |u l|) ≤ (r : ℝ) * ∑ l ∈ O, |u l|
  have hc : O.card * Gᶜ.card < Nat.choose O.card r := by
    rw [hsize]
    exact hcount
  have hgood : O.card * Gᶜ.card < O.card * good.card :=
    lt_of_lt_of_le hc (hlayer O hpos r hrO (fun l => |u l|))
  have hex : ∃ J ∈ good, J ∉ Gᶜ.image (layerDecode i u) := by
    by_contra h
    have hsub : good ⊆ Gᶜ.image (layerDecode i u) := by
      intro J hJ
      by_contra hmiss
      exact h ⟨J, hJ, hmiss⟩
    have hle : good.card ≤ Gᶜ.card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    exact (not_le_of_gt hgood) (Nat.mul_le_mul_left O.card hle)
  obtain ⟨J, hJ, hfree⟩ := hex
  have hsub : J ⊆ O :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ).1).1
  have hmass : (O.card : ℝ) * (∑ l ∈ J, |u l|) ≤
      (r : ℝ) * offNorm i u :=
    (Finset.mem_filter.mp hJ).2
  refine ⟨layerWord i u J, layer_pair i u hsub hfree, ?_⟩
  rw [layer_form i u hu hsub]
  have hβ : β * (O.card : ℝ) ≤ (O.card : ℝ) - 2 * (r : ℝ) := by
    rw [hsize]
    exact hb
  have hnonneg : 0 ≤ offNorm i u := by
    unfold offNorm
    exact Finset.sum_nonneg fun l _ => abs_nonneg _
  have hO : 0 < (O.card : ℝ) := by
    exact_mod_cast hpos
  by_contra! hfail
  have hstrict := mul_lt_mul_of_pos_left hfail hO
  have hbound := mul_le_mul_of_nonneg_right hβ hnonneg
  linarith only [hstrict, hbound, hmass]

end NearCube
