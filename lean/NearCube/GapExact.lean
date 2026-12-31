-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.GapProper
public import NearCube.GapHull
public import NearCube.GapRigid

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

/-- Theorem 12.2. The same threshold in m works at arbitrarily small
positive corner tolerances. For each K this detects every proper fiber. -/
theorem exact_core (ha : alphaStar < α) (hu : α < 1) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, ∀ e : Euc n ≃ᵃ[ℝ] Euc n,
      ∀ K : Set (Euc n × Euc m), IsConvexBody K →
      (e '' unitCube n) ×ˢ truncated m α ⊆ K → K ⊆ (e '' unitCube n) ×ˢ Q m →
      illuminationNumber K + ((nonfullBases e K).card+1)/2 ≤ 2^(n+m) ∧
      illuminationNumber K ≤ 2^(n+m) ∧
      (illuminationNumber K = 2^(n+m) ↔ K = (e '' unitCube n) ×ˢ Q m) := by
  obtain ⟨g⟩ := gap_data ha hu
  have ha' : 0 < α := by linarith [g.alphaLower]
  filter_upwards [g.ready] with m hm
  intro n e K hk hi ho
  have hdim : 0 < m := by have := hm.size;omega
  have hbase (b : Word n) : e (cubeCorner b) ∈ e '' unitCube n :=
    mem_image_of_mem _ (cubeCorner_mem_unitCube _)
  have hs (b) : (sliceAt K (e (cubeCorner b))).Nonempty :=
    ⟨0,hi ⟨hbase b,interior_subset (trunc_body hdim ha').2⟩⟩
  have hp : ∀ᶠ T : ℝ in 𝓝[>] 0, 0 < T := self_mem_nhdsWithin
  have he : ∀ᶠ T : ℝ in 𝓝[>] 0, T < g.ε/4 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos g.epos (by norm_num)))
  obtain ⟨T,⟨ht,ht'⟩,hf⟩ := ((hp.and he).and (nonfull_eventually e hk hs)).exists
  have hb := gap_affine hm ht ht'.le e hk
    (show (e '' unitCube n) ×ˢ scaledCore m α (T/20) ⊆ K from fun _ h =>
      hi ⟨h.1,exact_adjust ht (by linarith [g.esmall]) ha' h.2⟩) ho
  have hh := Finset.card_le_card hf
  refine ⟨by omega,by omega,?_,?_⟩
  · intro h
    have hn : nonfullBases e K = ∅ := Finset.card_eq_zero.mp (by omega)
    apply Subset.antisymm ho
    apply gap_contain e hk.convex
    intro b
    by_contra hs'
    have h1 : b ∈ nonfullBases e K :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ hx => (ho hx).2,hs'⟩
    simp [hn] at h1
  intro h
  rw [h]
  exact product_full hdim (outer_product e m)

end NearCube
