-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Profiles

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem uniform_step {P : Type} [TopologicalSpace P] [CompactSpace P] {m : ℕ}
    (C : P → Set (Euc m)) (z : P → Euc m) (c : Euc m) (V : Finset (Euc m))
    (hz : Continuous z) (ho : IsOpen {a : P × Euc m | a.2 ∈ interior (C a.1)})
    (hv : ∀ p, ∃ v ∈ V, Illuminates (C p) v (z p)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p, ∃ v ∈ V, ∃ t : ℝ, 0 < t ∧ ε*t < 1 ∧
      ∃ y ∈ C p, (1-ε*t) • y + (ε*t) • c = z p + t • v := by
  let S : Set (ℝ × P) :=
    {q | ∃ v ∈ V, ∃ t : ℝ, 0 < t ∧ q.1*t < 1 ∧
      ∃ y ∈ C q.2, (1-q.1*t) • y + (q.1*t) • c = z q.2 + t • v}
  have hlocal : ∀ p : P, ((0 : ℝ), p) ∈ interior S := by
    intro p
    obtain ⟨v, hvV, _, t, ht, hmem⟩ := hv p
    let a : ℝ × P → ℝ := fun q => q.1 * t
    let y : ℝ × P → Euc m := fun q =>
      (1 - a q)⁻¹ • (z q.2 + t • v - a q • c)
    have ha : Continuous a := continuous_fst.mul continuous_const
    have ha0 : a (0, p) = 0 := zero_mul t
    have hd : Continuous (fun q : ℝ × P => 1 - a q) :=
      continuous_const.sub ha
    have hn : Continuous (fun q : ℝ × P => z q.2 + t • v - a q • c) :=
      ((hz.comp continuous_snd).add continuous_const).sub
        (ha.smul continuous_const)
    have hy : ContinuousAt y ((0 : ℝ), p) := by
      have hne : 1 - a (0, p) ≠ 0 := by simp [ha0]
      exact (hd.continuousAt.inv₀ hne).smul hn.continuousAt
    have hg : ContinuousAt (fun q : ℝ × P => (q.2, y q)) ((0 : ℝ), p) :=
      continuous_snd.continuousAt.prodMk hy
    have hnear : (fun q : ℝ × P => (q.2, y q)) ⁻¹'
        {b : P × Euc m | b.2 ∈ interior (C b.1)} ∈ 𝓝 ((0 : ℝ), p) := by
      apply hg.preimage_mem_nhds
      apply ho.mem_nhds
      change y (0, p) ∈ interior (C p)
      simpa [y, ha0] using hmem
    have hsmall : {q : ℝ × P | a q < 1} ∈ 𝓝 ((0 : ℝ), p) := by
      apply (isOpen_lt ha continuous_const).mem_nhds
      change a (0, p) < 1
      simp [ha0]
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hsmall, hnear] with q hq hyq
    change a q < 1 at hq
    change y q ∈ interior (C q.2) at hyq
    refine ⟨v, hvV, t, ht, hq, y q, interior_subset hyq, ?_⟩
    change (1 - a q) • y q + a q • c = z q.2 + t • v
    dsimp only [y]
    rw [smul_inv_smul₀ (sub_pos.mpr hq).ne', sub_add_cancel]
  have hzero : ({0} : Set ℝ) ×ˢ (univ : Set P) ⊆ interior S := by
    rintro ⟨e, p⟩ ⟨he, _⟩
    change e = 0 at he
    subst e
    exact hlocal p
  obtain ⟨U, W, h₁, h₂, h₃, h₄, hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior hzero
  have hU : IsOpen U := by assumption
  have h0 : ({0} : Set ℝ) ⊆ U := by assumption
  have hP : (univ : Set P) ⊆ W := by assumption
  have hU0 : U ∈ 𝓝 (0 : ℝ) := hU.mem_nhds (h0 (mem_singleton 0))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU0
  obtain ⟨ε, hε, hεr⟩ := exists_between hr
  have hεU : ε ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]
    exact hεr
  refine ⟨ε, hε, ?_⟩
  intro p
  have hp : (ε, p) ∈ U ×ˢ W := ⟨hεU, hP (mem_univ p)⟩
  change (ε, p) ∈ S
  exact interior_subset (hsub hp)

end NearCube
