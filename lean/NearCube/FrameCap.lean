-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CapClasses

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {p r : ℝ}

/-- If the closed inner cube misses the boundary, the same frame improves. -/
theorem larger_concentric (hr : 0 < r) (hi : box (0 : Euc n) r ⊆ interior K) :
    ∃ s, r < s ∧ box (0 : Euc n) s ⊆ K := by
  let W : Set (ℝ × Euc n) := {q | q.1 • q.2 ∈ interior K}
  have hW : IsOpen W := isOpen_interior.preimage (continuous_fst.smul continuous_snd)
  have hs : ({r} : Set ℝ) ×ˢ Q n ⊆ W := by
    rintro ⟨a,x⟩ ⟨ha,hx⟩
    change a = r at ha
    subst a
    apply hi
    intro i
    change |r * x i - 0| ≤ r
    rw [sub_zero,abs_mul,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (by simpa using hx i)
  obtain ⟨A,D,h1,h2,h3,h4,ht⟩ := generalized_tube_lemma isCompact_singleton
    (outer_body n).isCompact hW hs
  have ha : IsOpen A := by assumption
  have hz : ({r} : Set ℝ) ⊆ A := by assumption
  have hd : Q n ⊆ D := by assumption
  obtain ⟨s,hA,hs⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] r, s ∈ A from
    mem_nhdsWithin_of_mem_nhds (ha.mem_nhds (hz rfl))).and self_mem_nhdsWithin).exists
  change r < s at hs
  have hp := hr.trans hs
  refine ⟨s,hs,fun x hx => ?_⟩
  have hv : s⁻¹ • x ∈ Q n := by
    intro i
    change |s⁻¹ * x i - 0| ≤ 1
    rw [sub_zero,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    simpa using hx i
  have hm : s • (s⁻¹ • x) ∈ interior K := ht (show (s,s⁻¹ • x) ∈ A ×ˢ D from ⟨hA,hd hv⟩)
  rw [smul_inv_smul₀ hp.ne'] at hm
  exact interior_subset hm

theorem concentric_cap (hn : 0 < n) (hp : capRange p) (hK : K ∈ concentricLevel n p)
    (G : Euc n ≃ᵃ[ℝ] Euc n) (hg : G '' K ⊆ unitCube n) :
    capCount n p ≤ (absent (G '' K)).card := by
  obtain ⟨E,he,hc⟩ := cube_change n
  let L := G.trans E
  have hl : L '' K = E '' (G '' K) := (Set.image_image E G K).symm
  have ho : L '' K ⊆ Q n := by rw [hl,← he]; exact Set.image_mono hg
  have hr : 0 < 1-2*p := by linarith [(cap_interval hp).2.1]
  have hm : ¬ box 0 (1-2*p) ⊆ interior (L '' K) := by
    intro hi
    obtain ⟨s,hs,hsi⟩ := larger_concentric hr hi
    have ha : s ∈ concentricFactors K := ⟨hr.trans hs,L,hsi,ho⟩
    exact hs.not_ge ((le_csSup (concentric_bdd hn K) ha).trans hK.2.2)
  have ht := missing_cap_interior hn hp.1 (by linarith) (hK.1.affine_image L) hm
  rw [hl] at ht
  refine ht.trans (le_of_eq (congrArg Finset.card ?_))
  ext w
  simp only [absent,Finset.mem_filter,← hc w,E.injective.mem_set_image]

theorem cap_lower_small : ∀ᶠ n : ℕ in atTop, ∀ p, capRange p →
    ∀ K ∈ concentricLevel n p, (deficit K:ℝ) ≤ (2:ℝ)^((605/1000:ℝ)*n) →
    capCount n p ≤ 8 * deficit K := by
  filter_upwards [intrinsic,eventually_gt_atTop (0:ℕ)] with n hf hn
  intro p hp K hK hk
  obtain ⟨P,G,hP,hG,_,h1,h2,_⟩ := hf K hK.1 hK.2.1 hk
  have hg : G '' K ⊆ unitCube n := (Set.image_mono hP.1).trans_eq hG
  exact (concentric_cap hn hp hK G hg).trans (h1.trans h2)

end NearCube
