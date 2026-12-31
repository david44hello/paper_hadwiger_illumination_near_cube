-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeLift

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {v w u : Word m} {x y : Word (m+1)} {c : Bool} {i : Fin m}

def projectedCode (T : Finset (Word (m+1))) (c : Bool) : Finset (Word m) :=
  (byParity T c).image dropBit

theorem code_disjoint {S : Finset (Word m)} (hs : separated 3 S)
    (hv : v ∈ S) (hw : w ∈ S) (hu : u ∈ codeBall v) (hu' : u ∈ codeBall w) : v = w := by
  by_contra h
  have hd := hs v hv w hw h
  have h1 := in_code_ball.mp hu
  have h2 := in_code_ball.mp hu'
  have h3 := hammingDist_triangle v u w
  rw [hammingDist_comm u w] at h3
  omega

theorem neighbors_projection (x : Word (m+1)) (i : Fin (m+1)) :
    dropBit (flipAt x i) ∈ codeBall (dropBit x) := by
  apply (ball_neighbor x _).mpr
  exact ⟨i,same_lift (by simp) (by simp)⟩

theorem projected_inj (T : Finset (Word (m+1))) (c : Bool) :
    Set.InjOn dropBit (byParity T c : Set (Word (m+1))) :=
  fun _ hx _ hy he => same_lift he ((in_parity.mp hx).2.trans (in_parity.mp hy).2.symm)

theorem projected_card (T : Finset (Word (m+1))) (c : Bool) :
    (projectedCode T c).card = (byParity T c).card :=
  Finset.card_image_of_injOn (projected_inj _ _)

theorem projected_separated {T : Finset (Word (m+1))} (h : oneNeighbor T) (c : Bool) :
    separated 3 (projectedCode T c) := by
  intro v hv w hw hne
  by_contra! hh
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hd := hamming_erase hi
  let u := flipAt v i
  have hu : u ∈ codeBall v := in_code_ball.mpr (hamming_flip _ _).le
  have hu' : u ∈ codeBall w := by
    rw [in_code_ball,hammingDist_comm]; exact (show hammingDist (flipAt v i) w ≤ 1 by omega)
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨j,hj⟩ := (ball_neighbor x u).mp hu
  obtain ⟨k,hk⟩ := (ball_neighbor y u).mp hu'
  rw [(in_parity.mp hx).2] at hj
  rw [(in_parity.mp hy).2] at hk
  have he := h (liftBit (!c) u) j k
    (by rw [← hj,flip_twice]; exact (in_parity.mp hx).1)
    (by rw [← hk,flip_twice]; exact (in_parity.mp hy).1)
  subst k
  exact hne (congrArg dropBit (bit_flip_inj j (hj.trans hk.symm)))

theorem projected_one {T : Finset (Word (m+1))}
    (h : ∀ c, separated 3 (projectedCode T c)) : oneNeighbor T := by
  intro x i j hi hj
  have h1 : flipAt x i ∈ byParity T (!oddWord x) := in_parity.mpr ⟨hi,odd_flip _ _⟩
  have h2 : flipAt x j ∈ byParity T (!oddWord x) := in_parity.mpr ⟨hj,odd_flip _ _⟩
  have he := code_disjoint (h (!oddWord x))
    (Finset.mem_image_of_mem dropBit h1) (Finset.mem_image_of_mem dropBit h2)
    (u := dropBit x) (by rw [in_code_ball,hammingDist_comm]; exact in_code_ball.mp (neighbors_projection x i))
    (by rw [in_code_ball,hammingDist_comm]; exact in_code_ball.mp (neighbors_projection x j))
  exact flip_bit_inj x (projected_inj _ _ h1 h2 he)

theorem projected_max {T : Finset (Word (m+1))} (ht : oneNeighbor T) (c : Bool) :
    (byParity T c).card ≤ codeSize m := by
  rw [← projected_card]
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),projected_separated ht c⟩)

end NearCube
