-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FlatRange

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {C U E : Finset (Word m)} {v w : Word m} {c : Bool}
  {S A : Finset (Word (m+1))} {x y : Word (m+1)}

theorem packed_volume (hc : separated 3 C) :
    (C.biUnion codeBall).card = C.card * (m+1) := by
  have hd : (C : Set (Word m)).PairwiseDisjoint codeBall := by
    intro v hv w hw hne
    exact Finset.disjoint_left.mpr fun _ h h' => hne (code_disjoint hc hv hw h h')
  rw [Finset.card_biUnion hd]
  simp [code_ball_card]

theorem code_sphere_bound (m : ℕ) : codeSize m * (m+1) ≤ 2^m := by
  obtain ⟨C,hC,hc⟩ := code_subset (le_refl (codeSize m))
  have h := Finset.card_le_univ (C.biUnion codeBall)
  rw [packed_volume hc,hC] at h
  simpa [Word] using h

theorem select_balls {a q : ℕ} (ha : a ≤ 2^m) (hq : q ≤ codeSize m)
    (hs : q ≤ a / (m+1)) :
    ∃ C U : Finset (Word m), separated 3 C ∧ C.card = q ∧ U.card = a ∧
      ∀ v ∈ C, codeBall v ⊆ U := by
  obtain ⟨C,hC,hc⟩ := code_subset hq
  have hV : (C.biUnion codeBall).card ≤ a := by
    rw [packed_volume hc,hC]; exact (Nat.le_div_iff_mul_le (by omega)).mp hs
  have hu : a ≤ (Finset.univ : Finset (Word m)).card := by simpa [Word] using ha
  obtain ⟨U,hU,_,he⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) hV hu
  exact ⟨C,U,hc,hC,he,fun v hv _ hw => hU (Finset.mem_biUnion.mpr ⟨v,hv,hw⟩)⟩

end NearCube
