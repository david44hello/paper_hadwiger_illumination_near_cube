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

private lemma cyclic_shifts (O : Finset (Fin n)) [NeZero O.card]
    (a : Fin n → ℝ) :
    ∃ t : ZMod O.card → (Fin n ↪ Fin n),
      (∀ b x, x ∈ O → t b x ∈ O) ∧
      ∀ x ∈ O, (∑ b : ZMod O.card, a (t b x)) = ∑ y ∈ O, a y := by
  let e : ZMod O.card ≃ ↥O :=
    Fintype.equivOfCardEq (by simp [ZMod.card])
  let s (b : ZMod O.card) (x : Fin n) : Fin n :=
    if hx : x ∈ O then (e (b + e.symm ⟨x, hx⟩)).val else x
  have hs (b : ZMod O.card) (x : Fin n) (hx : x ∈ O) :
      s b x = (e (b + e.symm ⟨x, hx⟩)).val := by
    simp only [s, dif_pos hx]
  have hmem (b : ZMod O.card) (x : Fin n) (hx : x ∈ O) :
      s b x ∈ O := by
    rw [hs b x hx]
    exact (e (b + e.symm ⟨x, hx⟩)).property
  have hinv (b : ZMod O.card) : Function.LeftInverse (s (-b)) (s b) := by
    intro x
    by_cases hx : x ∈ O
    · rw [hs b x hx, hs (-b) _ (e (b + e.symm ⟨x, hx⟩)).property]
      simp [← add_assoc]
    · simp [s, hx]
  let t (b : ZMod O.card) : Fin n ↪ Fin n :=
    ⟨s b, (hinv b).injective⟩
  refine ⟨t, hmem, ?_⟩
  intro x hx
  change (∑ b : ZMod O.card, a (s b x)) = ∑ y ∈ O, a y
  refine Finset.sum_bij (fun b _ => s b x) (fun b _ => hmem b x hx)
    ?_ ?_ (fun _ _ => rfl)
  · intro b _ c _ h
    rw [hs b x hx, hs c x hx] at h
    have he : e (b + e.symm ⟨x, hx⟩) = e (c + e.symm ⟨x, hx⟩) :=
      Subtype.ext h
    exact add_right_cancel (e.injective he)
  · intro y hy
    refine ⟨e.symm ⟨y, hy⟩ - e.symm ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
    rw [hs _ x hx, sub_add_cancel, Equiv.apply_symm_apply]

private lemma exists_le_scaled_mean {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) :
    ∃ b, (Fintype.card ι : ℝ) * v b ≤ ∑ c, v c := by
  obtain ⟨b, _, hb⟩ :=
    Finset.exists_min_image (Finset.univ : Finset ι) v Finset.univ_nonempty
  refine ⟨b, ?_⟩
  calc
    (Fintype.card ι : ℝ) * v b = ∑ _c : ι, v b := by
      simp [nsmul_eq_mul]
    _ ≤ ∑ c, v c := Finset.sum_le_sum hb

private lemma layer_cover_bound {α ι : Type*} [DecidableEq α] [Fintype ι]
    (S B : Finset α) (u : ι → α → α)
    (hu : ∀ b, Function.Injective (u b))
    (hcover : ∀ x ∈ S, ∃ b, u b x ∈ B) :
    S.card ≤ Fintype.card ι * B.card := by
  let T (b : ι) := S.filter (fun x => u b x ∈ B)
  have hs : S ⊆ Finset.univ.biUnion T := by
    intro x hx
    obtain ⟨b, hb⟩ := hcover x hx
    exact Finset.mem_biUnion.mpr
      ⟨b, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, hb⟩⟩
  have hT (b : ι) : (T b).card ≤ B.card := by
    calc
      (T b).card = ((T b).image (u b)).card :=
        (Finset.card_image_of_injOn (hu b).injOn).symm
      _ ≤ B.card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hx).2
  calc
    S.card ≤ (Finset.univ.biUnion T).card := Finset.card_le_card hs
    _ ≤ ∑ b, (T b).card := by
      apply Finset.card_biUnion_le
    _ ≤ ∑ _b : ι, B.card := Finset.sum_le_sum fun b _ => hT b
    _ = Fintype.card ι * B.card := by simp

theorem cyclic_layer (O : Finset (Fin n)) (hO : 0 < O.card) (r : ℕ) (hr : r ≤ O.card)
    (a : Fin n → ℝ) :
    Nat.choose O.card r ≤ O.card * ((O.powersetCard r).filter
      (fun J => (O.card:ℝ) * (∑ i ∈ J, a i) ≤ r * ∑ i ∈ O, a i)).card := by
  letI : NeZero O.card := ⟨ne_of_gt hO⟩
  obtain ⟨t, ht, hs⟩ := cyclic_shifts O a
  let good := (O.powersetCard r).filter
    (fun J => (O.card : ℝ) * (∑ i ∈ J, a i) ≤ r * ∑ i ∈ O, a i)
  have hcover : ∀ J ∈ O.powersetCard r,
      ∃ b : ZMod O.card, J.map (t b) ∈ good := by
    intro J hJ
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hJ
    have hsum : (∑ b : ZMod O.card, ∑ x ∈ J, a (t b x)) =
        (r : ℝ) * ∑ y ∈ O, a y := by
      calc
        (∑ b : ZMod O.card, ∑ x ∈ J, a (t b x)) =
            ∑ x ∈ J, ∑ b : ZMod O.card, a (t b x) := by
              rw [Finset.sum_comm]
        _ = ∑ _x ∈ J, ∑ y ∈ O, a y :=
          Finset.sum_congr rfl fun x hx => hs x (hsub hx)
        _ = (r : ℝ) * ∑ y ∈ O, a y := by
          simp [hcard, nsmul_eq_mul]
    obtain ⟨b, hb⟩ := exists_le_scaled_mean
      (fun b : ZMod O.card => ∑ x ∈ J, a (t b x))
    rw [ZMod.card, hsum] at hb
    have hJb : J.map (t b) ∈ O.powersetCard r := by
      apply Finset.mem_powersetCard.mpr
      constructor
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        exact ht b x (hsub hx)
      · rw [Finset.card_map, hcard]
    refine ⟨b, Finset.mem_filter.mpr ⟨hJb, ?_⟩⟩
    change (O.card : ℝ) * (∑ x ∈ J.map (t b), a x) ≤
      (r : ℝ) * ∑ y ∈ O, a y
    rw [Finset.sum_map]
    exact hb
  have hinj (b : ZMod O.card) :
      Function.Injective (fun J : Finset (Fin n) => J.map (t b)) := by
    intro J L h
    change J.map (t b) = L.map (t b) at h
    ext x
    have hx : t b x ∈ J.map (t b) ↔ t b x ∈ L.map (t b) := by
      rw [h]
    simpa [Finset.mem_map] using hx
  have hcount := layer_cover_bound (O.powersetCard r) good
    (fun (b : ZMod O.card) J => J.map (t b)) hinj hcover
  rw [Finset.card_powersetCard, ZMod.card] at hcount
  exact hcount

end NearCube
