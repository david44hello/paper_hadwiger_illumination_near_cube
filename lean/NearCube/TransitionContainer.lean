-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TransitionUpper
public import NearCube.IntrinsicCounts

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

theorem transition_container : ∀ᶠ n : ℕ in atTop, ∀ K : Set (Euc n),
    K ⊆ unitCube n → ((absent K).card:ℝ) ≤ (2:ℝ)^((606/1000:ℝ)*n) →
      uniqueContainer K (unitCube n) := by
  filter_upwards [rich_signs,eventually_ge_atTop (1:ℕ)] with n hr hn
  intro K ho hk
  obtain ⟨E,he,hc⟩ := cube_change n
  have ha : omissions (E '' K) = absent K := by
    ext w
    simp only [omissions,absent,Finset.mem_filter,← hc w,E.injective.mem_set_image]
  apply container_pull E (frame_volume E)
  rw [he]
  apply rich_container hn ((Set.image_mono ho).trans_eq he)
  apply hr
  rw [ha]
  exact hk.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))

theorem transition_intrinsic_upper : ∀ᶠ n : ℕ in atTop, ∀ K : Set (Euc n), IsConvexBody K →
    centerNear K → deficit K < n → ∃ P, uniqueContainer K P ∧
      (outsideVertices P K).ncard ≤ transitionMax n (deficit K) := by
  filter_upwards [intrinsic,transition_linear,transition_exp] with n hi ht he
  intro K h hn hk
  have hd : (deficit K:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast (show deficit K ≤ 2*n by omega)
  obtain ⟨P,G,hP,hG,_,h1,h2,_⟩ := hi K h hn (hd.trans he.1)
  have hg : G '' K ⊆ unitCube n := (Set.image_mono hP.1).trans_eq hG
  refine ⟨P,hP,?_⟩
  rw [outside_count hG,← deficit_invariant G K]
  exact ht _ (h.affine_image G) hg (by omega) (by rwa [deficit_invariant])

end NearCube
