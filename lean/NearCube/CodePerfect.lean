-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeBinary
public import NearCube.CodeCover

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m h a q k : ℕ} {S T U C : Finset (Word m)} {F : Set (Euc m)} {c : Bool}

def perfectPacking (C : Finset (Word m)) : Prop := separated 3 C ∧ coversWords C

theorem perfect_exists (h : m+1 = 2^k) : ∃ C : Finset (Word m), perfectPacking C := by
  obtain ⟨f,hi,hz,ho⟩ := bit_labeling h
  exact ⟨_,bit_separated hi hz 0,bit_cover ho 0⟩

theorem cover_volume (h : coversWords C) : C.biUnion codeBall = Finset.univ := by
  refine Finset.eq_univ_of_forall fun v => ?_
  obtain ⟨u,hu,hh⟩ := h v
  exact Finset.mem_biUnion.mpr ⟨u,hu,in_code_ball.mpr (by rwa [hammingDist_comm])⟩

theorem perfect_card (h : perfectPacking C) : C.card * (m+1) = 2^m := by
  rw [← packed_volume h.1,cover_volume h.2]
  simp [Word]

theorem cover_sphere_bound (m : ℕ) : 2^m ≤ coverSize m * (m+1) := by
  obtain ⟨C,hc,hs⟩ := minimum_cover m
  have h : (C.biUnion codeBall).card ≤ ∑ v ∈ C, (codeBall v).card := Finset.card_biUnion_le
  rw [cover_volume hs] at h
  simpa [Word,code_ball_card,hc] using h

theorem code_le_max (hs : separated 3 C) : C.card ≤ codeSize m :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hs⟩)

theorem cover_min_le (hs : coversWords C) : coverSize m ≤ C.card :=
  Nat.sInf_le (show C.card ∈ {k | ∃ S : Finset (Word m), S.card = k ∧ coversWords S} from
    ⟨C,rfl,hs⟩)

theorem power_code (h : m+1 = 2^k) :
    codeSize m * (m+1) = 2^m ∧ coverSize m * (m+1) = 2^m := by
  obtain ⟨C,hc⟩ := perfect_exists h
  exact ⟨le_antisymm (code_sphere_bound m) ((perfect_card hc).symm.le.trans
    (Nat.mul_le_mul_right _ (code_le_max hc.1))),
    le_antisymm ((Nat.mul_le_mul_right _ (cover_min_le hc.2)).trans_eq (perfect_card hc))
      (cover_sphere_bound m)⟩

end NearCube
