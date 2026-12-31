-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TrialSupport
public import NearCube.FaceLift

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ}

theorem trial_body (hk : 1 ≤ k) (hm : 2*k < m)
    (H : Finset (Fin m)) (hH : H.card = k) (w : Word m) (t : Coords m)
    (p : Profile m k) (hs : start p = trialPoint H w t)
    (hc : ∀ (G : {G : Finset (Fin m) // G.card = k}) (v : Word m),
      (p (some (G,v))).val = trialContact H w t G.val v) :
    IsPolytope (hull p) ∧ IsConvexBody (hull p) ∧ hull p ∈ faceFamily m k ∧
      trialPoint H w t ∈ hull p ∧ trialSupports H w t (hull p) := by
  have hp : IsPolytope (hull p) := by
    have hs' : (Set.range fun j : Label m k => (p j).val).Finite := Set.finite_range _
    refine ⟨hs'.toFinset,?_⟩
    unfold hull
    rw [hs'.coe_toFinset]
  obtain ⟨hf,hx⟩ := profile_family p
  rw [hs] at hx
  refine ⟨hp,face_body hk hm hf,hf,hx,?_⟩
  intro a ha
  let g := form (trialCoeff H w a)
  let U := {x : Euc m | g x ≤ g (trialPoint H w t)}
  have hu : Convex ℝ U := by
    intro x hx y hy r s hr hs he
    change g (r • x + s • y) ≤ _
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    change g x ≤ g (trialPoint H w t) at hx
    change g y ≤ g (trialPoint H w t) at hy
    linarith only [mul_le_mul_of_nonneg_left hx hr,mul_le_mul_of_nonneg_left hy hs,
      congrArg (fun a : ℝ => a*g (trialPoint H w t)) he]
  have hsub : hull p ⊆ U := by
    apply convexHull_min _ hu
    rintro _ ⟨j,rfl⟩
    rcases j with _ | ⟨G,v⟩
    · change g (start p) ≤ g (trialPoint H w t)
      rw [hs]
    · change (p (some (G,v))).val ∈ U
      rw [hc]
      exact trial_support (hH.trans G.property.symm) v w ha
  exact fun x hx => hsub hx

end NearCube
