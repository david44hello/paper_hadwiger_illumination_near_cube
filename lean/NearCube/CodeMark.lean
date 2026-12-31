-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeJoint

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {C U E : Finset (Word m)} {v w : Word m} {c : Bool}
  {S A : Finset (Word (m+1))} {x y : Word (m+1)}

def markedLifts (C : Finset (Word m)) (S : Finset (Word (m+1))) : Finset (Word (m+1)) :=
  Finset.univ.filter fun x => dropBit x ∈ C ∧ ∀ i, flipAt x i ∈ S

theorem mark_one (hc : separated 3 C) (S : Finset (Word (m+1))) :
    oneNeighbor (markedLifts C S) := by
  apply projected_one
  intro c
  have hs : projectedCode (markedLifts C S) c ⊆ C := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp (in_parity.mp hx).1).2.1
  exact fun v hv w hw => hc v (hs hv) w (hs hw)

theorem mark_bad (hm : 3 ≤ m+1) (hc : separated 3 C) (S : Finset (Word (m+1))) :
    cutBad S (prescribedRadii (markedLifts C S)) = markedLifts C S :=
  prescribe_bad hm (fun _ h => (Finset.mem_filter.mp h).2.2) (mark_one hc _)

theorem mark_even_bound (C : Finset (Word m)) (S : Finset (Word (m+1))) (U : Finset (Word m)) :
    (fullPenalty (markedLifts C S) (liftSet true U)).card ≤ C.card := by
  have h : fullPenalty (markedLifts C S) (liftSet true U) ⊆ liftSet false C := by
    intro x hx
    obtain ⟨hx,hn⟩ := Finset.mem_filter.mp hx
    refine in_lift_set.mpr ⟨(Finset.mem_filter.mp hx).2.1,?_⟩
    have h0 : flipAt x 0 ∈ liftSet true U := by
      by_contra hh
      exact hn ⟨0,hh⟩
    simpa using (in_lift_set.mp h0).2
  exact (Finset.card_le_card h).trans_eq (card_lift_set _ _)

theorem projected_star (hs : separated 2 A) (hx : x ∈ A)
    (h : codeBall (dropBit x) ⊆ A.image dropBit) :
    ∀ i, flipAt (flipAt x 0) i ∈ A := by
  intro i
  let y := flipAt (flipAt x 0) i
  have hy : dropBit y ∈ codeBall (dropBit x) := by
    simpa only [drop_flip_zero] using neighbors_projection (flipAt x 0) i
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp (h hy)
  have hp : oddWord z = oddWord x := by
    by_contra hn
    obtain ⟨j,hj⟩ := (ball_neighbor x _).mp hy
    have he' : z = flipAt x j := same_lift (by rw [hj,drop_lift,he])
      (by rw [odd_flip]; cases h1 : oddWord z <;> cases h2 : oddWord x <;> simp [h1,h2] at hn ⊢)
    exact independent_flip hs hx j (he' ▸ hz)
  have he' : z = y := same_lift he (by simp [y,hp])
  change y ∈ A
  rwa [← he']

theorem mark_penalty (ha : A ⊆ S) (hs : separated 2 A) (hv : v ∈ C)
    (h : codeBall v ⊆ A.image dropBit) :
    v ∈ (fullPenalty (markedLifts C S) A).image dropBit := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (h (by simp : v ∈ codeBall v))
  have hp := projected_star hs hx h
  refine Finset.mem_image.mpr ⟨flipAt x 0,Finset.mem_filter.mpr ⟨?_,?_⟩,drop_flip_zero _⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [drop_flip_zero],fun i => ha (hp i)⟩
  rintro ⟨i,hi⟩
  exact hi (hp i)

end NearCube
