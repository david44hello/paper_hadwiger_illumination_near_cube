-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TransitionContainer
public import NearCube.TransitionNear

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

/-- Theorem 8.5. Both maxima include attainment, by common examples. -/
theorem sharp_transition : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k < n →
    IsGreatest (cubeMisses n k) (transitionMax n k) ∧
    IsGreatest (intrinsicMisses n k) (transitionMax n k) := by
  filter_upwards [transition_cube_upper,transition_intrinsic_upper,transition_exp,
    transition_container,eventually_ge_atTop (8:ℕ)] with n h1 h2 hl hp hn
  intro k hk
  obtain ⟨S,T,he,hd⟩ := transition_examples (n := n) (k := k) (by omega) (by omega)
  let F := cutBody S (prescribedRadii T)
  have hr := prescribed_cuts (by omega : 3 ≤ n) S T
  have hF : IsConvexBody F := cut_body (by omega) hr
  have ho : F ⊆ unitCube n := fun _ h => h.1
  have hc : (absent F).card = transitionMax n k := by unfold F; rwa [cut_absent hr]
  have ha : ((absent F).card:ℝ) ≤ (2:ℝ)^((606/1000:ℝ)*n) := by
    apply le_trans _ (hl.1.trans hl.2)
    exact_mod_cast (show (absent F).card ≤ 2*n by rw [hc]; unfold transitionMax; split <;> omega)
  have hi : coordinatesOn (AffineEquiv.refl ℝ (Euc n)) (unitCube n) := by simp [coordinatesOn]
  have hh : (outsideVertices (unitCube n) F).ncard = transitionMax n k := by
    rw [outside_count hi]
    simpa using hc
  refine ⟨⟨⟨F,hF,ho,hd,ha,hc⟩,?_⟩,⟨⟨F,unitCube n,hF,cut_near hn hr,hd,hp F ho ha,hh⟩,?_⟩⟩
  · rintro _ ⟨L,hL,ho',rfl,ha',rfl⟩
    exact h1 L hL ho' ha' hk
  rintro _ ⟨K,P,hK,hnear,rfl,hP,rfl⟩
  obtain ⟨R,hR,hu⟩ := h2 K hK hnear hk
  rwa [container_unique hP hR]

end NearCube
