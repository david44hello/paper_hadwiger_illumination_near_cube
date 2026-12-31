-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PerfectRadii
public import NearCube.FlatSlot

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ} {S T P U : Finset (Word m)} {v u w : Word m}
  {i j : Fin m} {c : Bool} {F : Set (Euc m)} {r : Word m → Coords m}
  {x z : Euc m} {a b : Coords m} {δ : ℝ}

variable {V : CutPool m}

structure FixedPool (P S : Finset (Word m)) (r : Word m → Coords m) (V : CutPool m) : Prop where
  pos : poolPositive V
  holds : ∀ v ∈ P, pooled V v
  rows : ∀ v ∈ P, ∀ i, flipAt v i ∈ S → supplies V r v i

theorem full_slot (hm : 3 ≤ m) (hr : cutRadii S r) (v : Word m) :
    ∃ V : CutPool m, poolPositive V ∧ pooled V v ∧
      V.card ≤ 1 + (if v ∈ cutBad S r then 1 else 0) ∧
      ∀ i, flipAt v i ∈ S → supplies V r v i := by
  let D := (cutBad S r \ ∅) \ cutBad S r
  have he : D = ∅ := by simp [D]
  let f : {u // u ∈ D} → Fin m := fun _ => ⟨0,by omega⟩
  have hf (u : {u // u ∈ D}) : f u ∈ cutFree r ∅ u.val := by
    obtain ⟨u,hu⟩ := u; rw [he] at hu; simp at hu
  obtain ⟨W,hp,⟨a,ha,_⟩,hc,hh⟩ := cut_slot hm hr (E := cutBad S r) (A := ∅)
    (by simp) hf (Finset.notMem_empty v)
  refine ⟨W,hp,Finset.mem_image.mpr ⟨(v,a),ha,rfl⟩,hc,?_⟩
  intro i hi
  by_contra hn
  obtain ⟨h,_⟩ := hh i hi hn
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1

theorem perfect_pool (hm : 3 ≤ m) (hr : cutRadii S r) (P : Finset (Word m)) :
    ∃ V : CutPool m, FixedPool P S r V ∧ V.card ≤ P.card + (P ∩ cutBad S r).card := by
  choose D hp hv hc hh using full_slot hm hr
  let V := P.biUnion D
  have hs (v) (h : v ∈ P) : D v ⊆ V :=
    fun _ hu => Finset.mem_biUnion.mpr ⟨v,h,hu⟩
  refine ⟨V,⟨?_,?_,?_⟩,?_⟩
  · intro p h
    obtain ⟨v,_,h⟩ := Finset.mem_biUnion.mp h
    exact hp v p h
  · intro v h
    exact Finset.image_mono Prod.fst (hs v h) (hv v)
  · intro v h i hi
    obtain ⟨a,ha,h1⟩ := hh v i hi
    exact ⟨a,hs v h ha,h1⟩
  calc
    V.card ≤ ∑ v ∈ P, (D v).card := Finset.card_biUnion_le
    _ ≤ ∑ v ∈ P, (1 + if v ∈ cutBad S r then 1 else 0) :=
      Finset.sum_le_sum fun v _ => hc v
    _ = P.card + (P ∩ cutBad S r).card := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter]
      simp [Finset.filter_mem_eq_inter]

def poolLights (V : CutPool m) : Finset (Euc m) := V.image fun p => inwardAt p.1 p.2

theorem pooled_light (hp : poolPositive V) (hv : pooled V v) :
    ∃ d ∈ poolLights V, pointsIn v d := by
  obtain ⟨⟨u,a⟩,ha,rfl⟩ := Finset.mem_image.mp hv
  exact ⟨_,Finset.mem_image_of_mem _ ha,a,hp _ ha,rfl⟩

theorem pool_tube (hm : 3 ≤ m) (hF : openBody F) (hr : edgeRadii F r)
    (hV : FixedPool P (absent F) r V) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ v ∈ absent F, ∀ i, flipAt v i ∈ P →
      ∀ z ∈ F, (∀ k, k ≠ i → edgeGap v z k ≤ δ) →
        ∃ d ∈ poolLights V, Illuminates F d z := by
  refine Filter.eventually_all.mpr fun v => ?_
  by_cases hv : v ∈ absent F
  case neg => exact Eventually.of_forall fun _ h => (hv h).elim
  suffices h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, flipAt v i ∈ P →
      ∀ z ∈ F, (∀ k, k ≠ i → edgeGap v z k ≤ δ) →
        ∃ d ∈ poolLights V, Illuminates F d z from h.mono fun _ h _ => h
  refine Filter.eventually_all.mpr fun i => ?_
  by_cases hi : flipAt v i ∈ P
  case neg => exact Eventually.of_forall fun _ h => (hi h).elim
  obtain ⟨b,hb,hh⟩ := hV.rows _ hi i (by rwa [flip_twice])
  have hl (z) (hz : z ∈ F) := edge_row_light hm hF hr hv (hV.pos _ hb) hh hz
  filter_upwards [edge_tube hF.1.isCompact hl] with δ hδ
  intro _ z hz hc
  exact ⟨_,Finset.mem_image_of_mem (fun p => inwardAt p.1 p.2) hb,hδ z hz hc⟩

end NearCube
