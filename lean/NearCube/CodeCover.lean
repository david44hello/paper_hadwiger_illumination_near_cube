-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodePacking
public import NearCube.CodeTranslate
public import NearCube.OpenFiber

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S U R T A : Finset (Word m)} {v w : Word m} {i j : Fin m} {c : Bool}

theorem minimum_cover (m : ℕ) : ∃ C : Finset (Word m), C.card = coverSize m ∧ coversWords C := by
  let L := {k | ∃ C : Finset (Word m), C.card = k ∧ coversWords C}
  have h : L.Nonempty :=
    ⟨_,Finset.univ,rfl,fun v => ⟨v,Finset.mem_univ _,by simp⟩⟩
  exact Nat.sInf_mem h

theorem lift_cover (m : ℕ) :
    ∃ D : Finset (Word (m+1)), D.card = 2*coverSize m ∧
      ∀ x : Word (m+1), ∃ i, flipAt x i ∈ D := by
  obtain ⟨C,hc,hs⟩ := minimum_cover m
  let D := Finset.univ.filter fun x : Word (m+1) => dropBit x ∈ C
  have hp (c : Bool) : projectedCode D c = C := by
    ext v
    constructor
    · intro hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp (in_parity.mp hx).1).2
    intro hv
    exact Finset.mem_image.mpr ⟨liftBit c v,by simp [D,hv],drop_lift _ _⟩
  refine ⟨D,?_,?_⟩
  · have h := parity_partition D false
    rw [← projected_card,← projected_card,hp,hp,hc] at h
    omega
  intro x
  obtain ⟨u,hu,hd⟩ := hs (dropBit x)
  obtain ⟨i,hi⟩ := (ball_neighbor x u).mp (in_code_ball.mpr hd)
  exact ⟨i,by rw [hi]; simp [D,hu]⟩

theorem covering_upper {F : Set (Euc m)} (hm : 3 ≤ m) (hF : IsConvexBody F)
    (ho : F ⊆ unitCube m) (he : meetsOpenEdges F)
    (h : U ⊆ absent F) (hu : separated 2 U) :
    illuminationNumber F + U.card ≤ 2^m + U.card * coverSize (m-1) / 2^(m-1) := by
  cases m with
  | zero => omega
  | succ n =>
    obtain ⟨D,hD,hd⟩ := lift_cover n
    obtain ⟨A,hA,hc,hn⟩ := thin_cover U D hd
    have ha : separated 2 A := fun v hv w hw => hu v (hA hv) w (hA hw)
    have hle := open_fiber hm hF.isCompact hF.convex ho he (hA.trans h) ha hn
    rw [Nat.succ_sub_one]
    have hdiff : U.card - A.card ≤ U.card * coverSize n / 2^n := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [hD,pow_succ] at hc
      nlinarith
    omega

end NearCube
