-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FlatPool
public import NearCube.EdgeLower

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S A T : Finset (Word m)} {r : Word m → Coords m}
  {v w u : Word m} {i j : Fin m} {x z d : Euc m} {t : ℝ} {a : Coords m}

variable {V : CutPool m}

def unusedPool (V : CutPool m) : Finset (Word m) := (V.image Prod.fst)ᶜ

theorem unused_iff : v ∈ unusedPool V ↔ ¬ pooled V v := Finset.mem_compl

theorem pool_mem (h : (v,a) ∈ V) : pooled V v :=
  Finset.mem_image.mpr ⟨(v,a),h,rfl⟩

theorem unused_subset (hm : 1 ≤ m) (hp : poolPositive V) (hl : poolServes S r V) :
    unusedPool V ⊆ S := by
  intro v hv
  by_contra hn
  obtain ⟨⟨w,a⟩,hw,he⟩ := hl v ⟨0,hm⟩
  rw [cut_tip_other hn] at he
  have hwv : w = v := cut_unique_corner (hp _ hw) he
  subst w
  exact (unused_iff.mp hv) (pool_mem hw)

theorem unused_sep (hp : poolPositive V) (hl : poolServes S r V) :
    separated 2 (unusedPool V) := by
  intro v hv w hw hne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  obtain ⟨⟨u,a⟩,hu,he⟩ := hl v i
  have he' : u = v ∨ u = flipAt v i := cut_either (hp _ hu) he
  refine two_le_hamming_of_edge (a := u) hi ?_ ?_ ?_
  · intro j hj
    rcases he' with h|h
    · rw [h]
    simp [h,flipAt,hj]
  · rintro rfl
    exact (unused_iff.mp hv) (pool_mem hu)
  rintro rfl
  exact (unused_iff.mp hw) (pool_mem hu)

theorem pool_fallback (hr : cutRadii S r) (hp : poolPositive V) (hl : poolServes S r V)
    (hw : flipAt v i ∈ S) (hn : ¬ supplies V r v i) :
    i ∈ cutFree r (unusedPool V) v ∧
    (cutTouch S r v i → supplies V r (flipAt v i) i) := by
  obtain ⟨⟨u,a⟩,hu,he⟩ := hl (flipAt v i) i
  change Illuminates _ (inwardAt u a) _ at he
  have hh := cut_either (hp _ hu) he
  rw [flip_twice] at hh
  rcases hh with rfl|rfl
  · have hshort : r (flipAt v i) i < 1 := by
      apply lt_of_le_of_ne (hr.1 _ hw i).2
      intro h
      rw [cut_one hw h,flip_twice] at he
      exact flip_distinct v i (cut_unique_corner (hp _ hu) he)
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,hshort⟩,fun ht => ⟨a,hu,?_⟩⟩
    · exact fun h => (unused_iff.mp h) (pool_mem hu)
    apply cut_must hr (cut_touch_flip ht).2.1
    rw [← cut_touch_same (cut_touch_flip ht)]
    exact he
  exact (hn ⟨a,hu,cut_must hr hw he⟩).elim

theorem pool_fails (hb : v ∈ cutBad S r \ unusedPool V)
    (hp : poolPositive V) (hd : v ∉ poolDoubles V) :
    ∃ i, ¬ supplies V r v i := by
  have hv : pooled V v := by
    by_contra h
    exact (Finset.mem_sdiff.mp hb).2 (unused_iff.mpr h)
  obtain ⟨⟨w,a⟩,hw,he⟩ := Finset.mem_image.mp hv
  change w = v at he
  subst w
  by_contra! hall
  apply (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2.2
  refine ⟨a,hp _ hw,fun i => ?_⟩
  obtain ⟨b,hb',hr⟩ := hall i
  have he : a = b := by
    by_contra h
    exact hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b,hw,hb',h⟩)
  rw [he]
  exact hr

theorem pool_covers (hr : cutRadii S r) (hp : poolPositive V) (hl : poolServes S r V) :
    coversPenalty S r (unusedPool V) (poolDoubles V) := by
  have h (v) (hb : v ∈ cutBad S r \ unusedPool V) (hd : v ∉ poolDoubles V) :
      ∃ i ∈ cutFree r (unusedPool V) v, ¬ supplies V r v i ∧
        (cutTouch S r v i → supplies V r (flipAt v i) i) := by
    obtain ⟨i,hi⟩ := pool_fails hb hp hd
    obtain ⟨h1,h2⟩ := pool_fallback hr hp hl
      ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2.1 i) hi
    exact ⟨i,h1,hi,h2⟩
  constructor
  · intro v hv
    obtain ⟨hb,hem⟩ := Finset.mem_filter.mp hv
    by_contra hd
    obtain ⟨i,hi,_⟩ := h v hb hd
    simp [hem] at hi
  intro e he
  obtain ⟨v,hv,he⟩ := Finset.mem_biUnion.mp he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨_,ht,hw,hv',hw'⟩ := Finset.mem_filter.mp hi
  by_cases h1 : v ∈ poolDoubles V
  · exact ⟨v,by simp,h1⟩
  by_cases h2 : flipAt v i ∈ poolDoubles V
  · exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),h2⟩
  obtain ⟨j,hj,_,hs⟩ := h v hv h1
  obtain ⟨k,hk,hf,_⟩ := h _ hw h2
  rw [hv',Finset.mem_singleton] at hj
  rw [hw',Finset.mem_singleton] at hk
  subst j k
  exact (hf (hs ht)).elim

end NearCube
