-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem select_edges {α β : Type} [Finite α] (f : α → β)
    (hf : Function.Injective f) (E : α → Finset (Finset β))
    (hsize : ∀ v, 2 ≤ (E v).card) (hedge : ∀ v, ∀ e ∈ E v, f v ∈ e ∧ e.card ≤ 2) :
    ∃ g : α → Finset β, Function.Injective g ∧ ∀ v, g v ∈ E v := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' E).mp
  intro S
  let R := fun v e => e ∈ E v
  have h1 (v) (hv : v ∈ S) : 2 ≤ ((S.biUnion E).bipartiteAbove R v).card := by
    apply (hsize v).trans
    apply Finset.card_le_card
    exact fun e he => Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v,hv,he⟩,he⟩
  have h2 (e) (he : e ∈ S.biUnion E) : (S.bipartiteBelow R e).card ≤ 2 := by
    obtain ⟨v,_,he⟩ := Finset.mem_biUnion.mp he
    rw [← Finset.card_image_of_injective _ hf]
    apply le_trans _ (hedge v e he).2
    apply Finset.card_le_card
    intro b hb
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hb
    exact (hedge u e (Finset.mem_filter.mp hu).2).1
  have hh := Finset.card_mul_le_card_mul R h1 h2
  omega

theorem match_live {m : ℕ} {A : Finset (Word m)}
    (h : ∀ v, liveVertex A v → ∃ i j : Fin m, i ≠ j ∧
      liveVertex A (flipAt v i) ∧ liveVertex A (flipAt v j)) :
    ∃ p : {v // liveVertex A v} → Fin m,
      (∀ v, liveVertex A (flipAt v.val (p v))) ∧
      ∀ v w, flipAt v.val (p v) = w.val → p w ≠ p v := by
  let V := {v // liveVertex A v}
  let arrow := fun (v : V) (i : Fin m) => ({v.val,flipAt v.val i} : Finset (Word m))
  let I := fun (v : V) => Finset.univ.filter (fun i => liveVertex A (flipAt v.val i))
  let E := fun (v : V) => (I v).image (arrow v)
  have hd (v : V) (i : Fin m) : flipAt v.val i ≠ v.val := by
    intro he
    have he' := congrFun he i
    cases hh : v.val i <;> simp [flipAt,hh] at he'
  have h1 (v : V) : 2 ≤ (E v).card := by
    obtain ⟨i,j,hij,hi,hj⟩ := h v.val v.property
    have he : arrow v i ≠ arrow v j := by
      intro he'
      have hh : flipAt v.val i ∈ arrow v j := he' ▸ (by simp [arrow] : flipAt v.val i ∈ arrow v i)
      have hh' : flipAt v.val i = flipAt v.val j := by simpa [arrow,hd] using hh
      have heq := congrFun hh' i
      cases hvi : v.val i <;> simp [flipAt,hij,hvi] at heq
    have hsub : ({arrow v i,arrow v j} : Finset _) ⊆ E v :=
      Finset.insert_subset (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
        (Finset.singleton_subset_iff.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)))
    simpa only [Finset.card_pair he] using Finset.card_le_card hsub
  have h2 (v : V) (e) (he : e ∈ E v) : v.val ∈ e ∧ e.card ≤ 2 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    simp [arrow,(hd v i).symm]
  obtain ⟨g,hg,hm⟩ := select_edges (fun v : V => v.val) Subtype.val_injective E h1 h2
  have hex (v : V) : ∃ i, liveVertex A (flipAt v.val i) ∧ arrow v i = g v := by
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (hm v)
    exact ⟨i,(Finset.mem_filter.mp hi).2,he⟩
  choose p hp he using hex
  refine ⟨p,hp,?_⟩
  intro v w hv hw
  have hge : g v = g w := by
    rw [← he,← he]
    unfold arrow
    rw [hw,← hv,flip_twice,Finset.pair_comm]
  exact hd v (p v) (hv.trans (congrArg Subtype.val (hg hge).symm))

end NearCube
