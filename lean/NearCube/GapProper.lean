-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.GapAffine
public import NearCube.GapDistance
public import NearCube.CornerHull

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

theorem proper_eventually (hc : IsCompact F) (hf : Convex ℝ F) (hne : F.Nonempty)
    (hs : F ⊂ Q m) : ∀ᶠ T : ℝ in 𝓝[>] 0, (farWords F T).Nonempty := by
  have hw : ∃ w : Word m, signedVertex w ∉ F := by
    by_contra! h
    apply hs.2
    apply box_of_corners zero_le_one hc hf hne
    intro w
    exact ⟨_,h w,fun i => by cases h : w i <;> norm_num [signedVertex,h]⟩
  obtain ⟨w,hw⟩ := hw
  have hd := corner_distance_pos hc hne hw
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with T ht hu
  exact ⟨w,(far_distance ht hne).mpr (le_of_lt hu)⟩

theorem exact_adjust (hT : 0 < T) (hT' : T < 1)
    (ha : 0 < α) : scaledCore m α (T/20) ⊆ truncated m α := by
  intro x hx
  obtain ⟨h1,h2⟩ := (scaled_core_iff (show T/20 < 1 by linarith)).mp hx
  refine ⟨fun i => ?_,h2.trans (mul_le_of_le_one_left (by positivity) (by linarith))⟩
  change |x i - 0| ≤ _
  rw [sub_zero]
  linarith [h1 i]

theorem nonfull_eventually (e : Euc n ≃ᵃ[ℝ] Euc n) (hk : IsConvexBody K)
    (hi : ∀ b, (sliceAt K (e (cubeCorner b))).Nonempty) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, nonfullBases e K ⊆ farBases e K T := by
  have hs (b) : ∀ᶠ T : ℝ in 𝓝[>] 0, b ∈ nonfullBases e K → b ∈ farBases e K T := by
    by_cases hb : b ∈ nonfullBases e K
    · filter_upwards [proper_eventually (gap_slice_compact hk _) (gap_slice_convex hk.convex _)
        (hi b) (Finset.mem_filter.mp hb).2] with T ht
      exact fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
    exact Eventually.of_forall fun _ h => (hb h).elim
  filter_upwards [Filter.eventually_all.mpr hs] with T ht
  exact fun b hb => ht b hb

end NearCube
