-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FlatPenalty
public import NearCube.FlatSlot
public import NearCube.FlatSupply
public import NearCube.FlatMatch
public import NearCube.FlatBad
public import NearCube.OpenGraph

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S A T : Finset (Word m)} {r : Word m → Coords m}
  {v w u : Word m} {i j : Fin m} {x z d : Euc m} {t : ℝ} {a : Coords m}

variable {V : CutPool m}

variable {E : Finset (Word m)}
  {f : {v // v ∈ (cutBad S r \ A) \ E} → Fin m}

theorem cuts_bound (hm : 3 ≤ m) (hr : cutRadii S r) (ha : A ⊆ S)
    (hs : separated 2 A) :
    illuminationNumber (cutBody S r) + A.card ≤ 2^m + cutPenalty S r A := by
  obtain ⟨E,hE,hcard,hcov⟩ := cut_penalty_choice S r A
  obtain ⟨f,hf,hg⟩ := cut_no_clash hr (cut_bad_separated hm hr) hcov.1 hcov.2
  have slot (v : Word m) (hv : v ∉ A) := cut_slot hm hr hE hf hv
  choose! D hpos hcor hsize hrows using slot
  let V := Aᶜ.biUnion D
  have hsub (v) (hv : v ∉ A) : D v ⊆ V :=
    fun _ hx => Finset.mem_biUnion.mpr ⟨v,Finset.mem_compl.mpr hv,hx⟩
  have hp : poolPositive V := by
    intro p hp
    obtain ⟨v,hv,hp⟩ := Finset.mem_biUnion.mp hp
    exact hpos v (Finset.mem_compl.mp hv) p hp
  have hc (v) (hv : v ∉ A) : hasCorner V S r v := by
    obtain ⟨a,ha,hh⟩ := hcor v hv
    exact ⟨a,hsub v hv ha,hh⟩
  have skip (v) (hv : v ∉ A) (i) (hw : flipAt v i ∈ S) (hn : ¬ supplies V r v i) :
      ∃ h : v ∈ (cutBad S r \ A) \ E, f ⟨v,h⟩ = i := by
    apply hrows v hv i hw
    rintro ⟨a,ha,hh⟩
    exact hn ⟨a,hsub v hv ha,hh⟩
  have hl : poolServes S r V := by
    apply pool_enough (by omega) hr ha hp hc
    intro v i hw hn
    by_cases hv : v ∈ A
    · have hwa := independent_flip hs hv i
      refine ⟨hwa,fun ht => ?_⟩
      by_contra h
      obtain ⟨h',he⟩ := skip _ hwa i (cut_touch_flip ht).2.1 h
      have hfr := hf ⟨_,h'⟩
      rw [he] at hfr
      exact (Finset.mem_filter.mp hfr).2.1 (by rw [flip_twice]; exact hv)
    obtain ⟨h',he⟩ := skip v hv i hw hn
    have hfr := hf ⟨_,h'⟩
    rw [he] at hfr
    have hwa := (Finset.mem_filter.mp hfr).2.1
    refine ⟨hwa,fun ht => ?_⟩
    by_contra h
    obtain ⟨h'',he'⟩ := skip _ hwa i (cut_touch_flip ht).2.1 h
    apply hg ⟨_,h'⟩ ⟨_,h''⟩
    · rw [he]
    · rw [he]; exact ht
    exact he'.trans he.symm
  have hcount : V.card ≤ Aᶜ.card + E.card := by
    have hsub' : E ⊆ Aᶜ :=
      fun v hv => Finset.mem_compl.mpr (Finset.mem_sdiff.mp (hE hv)).2
    calc
      V.card ≤ ∑ v ∈ Aᶜ, (D v).card := Finset.card_biUnion_le
      _ ≤ ∑ v ∈ Aᶜ, (1 + if v ∈ E then 1 else 0) :=
        Finset.sum_le_sum fun v hv => hsize v (Finset.mem_compl.mp hv)
      _ = Aᶜ.card + E.card := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter]
        have he : Aᶜ.filter (fun v => v ∈ E) = E := by
          ext v; exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨hsub' h,h⟩⟩
        simp [he]
  have hc' : Aᶜ.card + A.card = 2^m := by
    rw [Finset.card_compl_add_card]
    simp [Word]
  have hi := pool_upper hm hr hl
  omega

end NearCube
