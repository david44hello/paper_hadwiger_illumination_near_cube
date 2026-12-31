-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeCount

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S A T : Finset (Word m)} {r : Word m → Coords m}
  {v w u : Word m} {i j : Fin m} {x z d : Euc m} {t : ℝ} {a : Coords m}

theorem cut_small_radii (h : ∀ v i, 0 < r v i ∧ r v i < 1/2) :
    cutRadii Finset.univ r := by
  refine ⟨fun v _ i => ⟨(h v i).1,by linarith [(h v i).2]⟩,?_⟩
  intro v _ i _
  linarith [(h v i).2,(h (flipAt v i) i).2]

theorem cut_no_pairs (h : ∀ v ∈ S, ∀ i, r v i < 1/2) (A : Finset (Word m)) :
    cutPairs S r A = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro e he
  obtain ⟨v,_,hh⟩ := Finset.mem_biUnion.mp he
  obtain ⟨i,hi,_⟩ := Finset.mem_image.mp hh
  obtain ⟨_,⟨hv,hw,ht⟩,_⟩ := Finset.mem_filter.mp hi
  linarith [h v hv i,h _ hw i]

theorem cut_small_penalty (hm : 1 ≤ m) (h : ∀ v ∈ S, ∀ i, r v i < 1/2)
    (hs : separated 2 A) :
    cutPenalty S r A = (fullPenalty (cutBad S r) A).card := by
  rw [cutPenalty,cut_no_pairs h,Finset.card_empty,add_zero]
  congr 1
  ext v
  constructor
  · intro hv
    obtain ⟨hb,he⟩ := Finset.mem_filter.mp hv
    have ht := (Finset.mem_sdiff.mp hb).1
    refine Finset.mem_filter.mpr ⟨ht,?_⟩
    rintro ⟨i,hi⟩
    have hh : i ∈ cutFree r A v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,
      by linarith [h _ ((Finset.mem_filter.mp ht).2.1 i) i]⟩
    simp [he] at hh
  intro hh
  obtain ⟨hb,hn⟩ := Finset.mem_filter.mp hh
  have ha : v ∉ A := fun hv => hn ⟨⟨0,hm⟩,independent_flip hs hv _⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb,ha⟩,
    Finset.eq_empty_of_forall_notMem fun i hi => hn ⟨i,(Finset.mem_filter.mp hi).2.1⟩⟩

theorem full_parity (hm : 1 ≤ m) (T : Finset (Word m)) (c : Bool) :
    fullPenalty T (colorClass m (!c)) = byParity T c := by
  haveI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  ext v
  simp [fullPenalty,hasNeighbor]

theorem cuts_all (hm : 3 ≤ m) (h : ∀ v i, 0 < r v i ∧ r v i < 1/2) :
    illuminationNumber (cutBody Finset.univ r) =
      2^(m-1) + parityMin (cutBad Finset.univ r) := by
  have hm' : 1 ≤ m := by omega
  have hr := cut_small_radii h
  have hh : ∀ v ∈ (Finset.univ : Finset (Word m)), ∀ i, r v i < 1/2 :=
    fun v _ i => (h v i).2
  have hpow : 2^m = (2:ℕ)*2^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel hm']
  apply le_antisymm
  · have hu (c : Bool) : illuminationNumber (cutBody Finset.univ r) ≤
        2^(m-1) + (byParity (cutBad Finset.univ r) c).card := by
      have hs := color_separated (m := m) (!c)
      have h1 := cuts_bound hm hr (Finset.subset_univ _) hs
      rw [cut_small_penalty hm' hh hs,full_parity hm',color_card hm'] at h1
      omega
    unfold parityMin
    have h1 := hu false
    have h2 := hu true
    omega
  obtain ⟨A,hA,hs,hopt⟩ := cut_optimum hm hr
  rw [cut_small_penalty hm' hh hs] at hopt
  have hp := penalty_count hm hs (cut_bad_separated hm hr)
  have hi := cuts_general hm hr
  omega

end NearCube
