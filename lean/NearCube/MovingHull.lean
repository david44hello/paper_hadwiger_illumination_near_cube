-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Profiles

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem moving_hull_interior {P : Type} [TopologicalSpace P] {m : ℕ}
    {C : P → Set (Euc m)} {c : Euc m}
    (conv : ∀ p, Convex ℝ (C p))
    (hc : c ∈ interior (⋂ p, C p))
    (sections : ∀ p, ∀ y ∈ C p, ∃ f : P → Euc m, Continuous f ∧ f p = y ∧ ∀ q, f q ∈ C q) :
    IsOpen {z : P × Euc m | z.2 ∈ interior (C z.1)} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨p, y⟩ hy
  change y ∈ interior (C p) at hy
  have hline : Continuous (fun t : ℝ => y + t • (y - c)) := by
    fun_prop
  have hzero : (0 : ℝ) ∈ (fun t : ℝ => y + t • (y - c)) ⁻¹' interior (C p) := by
    simpa only [Set.mem_preimage, zero_smul, add_zero] using hy
  have hnear : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), y + t • (y - c) ∈ interior (C p) :=
    (isOpen_interior.preimage hline).mem_nhds hzero
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t :=
    self_mem_nhdsWithin
  obtain ⟨δ, hδ, hy'⟩ := (hpos.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨f, hf, hfp, hfmem⟩ :=
    sections p (y + δ • (y - c)) (interior_subset hy')
  let w : P × Euc m → Euc m :=
    fun z => δ⁻¹ • ((1 + δ) • z.2 - f z.1)
  have hw : Continuous w := by
    unfold w
    fun_prop
  have hbase : (p, y) ∈ w ⁻¹' interior (⋂ q, C q) := by
    change δ⁻¹ • ((1 + δ) • y - f p) ∈ interior (⋂ q, C q)
    have heq : (1 + δ) • y - (y + δ • (y - c)) = δ • c := by
      rw [add_smul, one_smul, smul_sub]
      abel
    rw [hfp, heq, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
    exact hc
  have hopen : IsOpen (w ⁻¹' interior (⋂ q, C q)) :=
    isOpen_interior.preimage hw
  refine Filter.mem_of_superset (hopen.mem_nhds hbase) ?_
  intro z hz
  change w z ∈ interior (⋂ q, C q) at hz
  change z.2 ∈ interior (C z.1)
  have hwz : w z ∈ interior (C z.1) :=
    interior_mono (iInter_subset C z.1) hz
  have hden : 0 < 1 + δ := by positivity
  have hinv : 0 < (1 + δ)⁻¹ := inv_pos.mpr hden
  have hwδ : δ • w z = (1 + δ) • z.2 - f z.1 := by
    dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  refine (conv z.1).openSegment_interior_closure_subset_interior hwz
    (subset_closure (hfmem z.1)) ?_
  refine ⟨(1 + δ)⁻¹ * δ, (1 + δ)⁻¹, mul_pos hinv hδ, hinv, ?_, ?_⟩
  · calc
      (1 + δ)⁻¹ * δ + (1 + δ)⁻¹ = (1 + δ)⁻¹ * (1 + δ) := by ring
      _ = 1 := inv_mul_cancel₀ hden.ne'
  · rw [mul_smul, ← smul_add, hwδ, sub_add_cancel, smul_smul,
      inv_mul_cancel₀ hden.ne', one_smul]

end NearCube
