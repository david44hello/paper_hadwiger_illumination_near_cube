-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

private lemma normalized_sum_mem {n : ℕ} {C : Set (Euc n)}
    (hC : Convex ℝ C) {c d : Euc n} (hc : c ∈ C) (hd : d ∈ C)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    (a + b)⁻¹ • (a • c + b • d) ∈ C := by
  have hi : 0 ≤ (a + b)⁻¹ := inv_nonneg.mpr hab.le
  rw [smul_add, smul_smul, smul_smul]
  exact hC hc hd (mul_nonneg hi ha) (mul_nonneg hi hb)
    (by rw [← mul_add, inv_mul_cancel₀ hab.ne'])

private lemma exists_weighted_sum {n : ℕ} {C : Set (Euc n)}
    (hC : Convex ℝ C) {c d : Euc n} (hc : c ∈ C) (hd : d ∈ C)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ e ∈ C, (a + b) • e = a • c + b • d := by
  rcases (add_nonneg ha hb).eq_or_lt with hab | hab
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    exact ⟨c, hc, by simp [ha0, hb0]⟩
  · refine ⟨_, normalized_sum_mem hC hc hd ha hb hab, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hab.ne', one_smul]

private def pointHull {n : ℕ} (C : Set (Euc n)) (x : Euc n) : Set (Euc n) :=
  (fun p : ℝ × Euc n => (1 - p.1) • x + p.1 • p.2) ''
    (Icc (0 : ℝ) 1 ×ˢ C)

private lemma pointHull_convex {n : ℕ} {C : Set (Euc n)}
    (hC : Convex ℝ C) (x : Euc n) :
    Convex ℝ (pointHull C x) := by
  intro y hy z hz a b ha hb hab
  rcases hy with ⟨⟨s, c⟩, ⟨⟨hs0, hs1⟩, hc⟩, rfl⟩
  rcases hz with ⟨⟨t, d⟩, ⟨⟨ht0, ht1⟩, hd⟩, rfl⟩
  have has : 0 ≤ a * s := mul_nonneg ha hs0
  have hbt : 0 ≤ b * t := mul_nonneg hb ht0
  obtain ⟨e, he, heq⟩ := exists_weighted_sum hC
    (show c ∈ C from hc) (show d ∈ C from hd) has hbt
  have hw : a * s + b * t ≤ 1 := by
    calc
      a * s + b * t ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hs1 ha)
          (mul_le_mul_of_nonneg_left ht1 hb)
      _ = 1 := by simpa only [mul_one] using hab
  have hk : 1 - (a * s + b * t) = a * (1 - s) + b * (1 - t) := by
    calc
      1 - (a * s + b * t) = a + b - (a * s + b * t) := by rw [hab]
      _ = a * (1 - s) + b * (1 - t) := by ring
  refine ⟨(a * s + b * t, e), ⟨⟨add_nonneg has hbt, hw⟩, he⟩, ?_⟩
  change (1 - (a * s + b * t)) • x + (a * s + b * t) • e =
    a • ((1 - s) • x + s • c) + b • ((1 - t) • x + t • d)
  rw [heq, hk, add_smul]
  simp only [smul_add, smul_smul]
  abel

private lemma pointHull_spec {n : ℕ} {C Q' : Set (Euc n)}
    (hC : IsConvexBody C) (hQ : IsConvexBody Q') (hsub : C ⊆ Q')
    {x : Euc n} (hx : x ∈ Q') :
    IsConvexBody (pointHull C x) ∧ C ⊆ pointHull C x ∧
      pointHull C x ⊆ Q' ∧ x ∈ pointHull C x := by
  have hCF : C ⊆ pointHull C x := by
    intro c hc
    refine ⟨(1, c), ⟨⟨zero_le_one, le_rfl⟩, hc⟩, ?_⟩
    simp
  have hcompact : IsCompact (pointHull C x) := by
    have hi : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
    unfold pointHull
    apply (hi.prod hC.isCompact).image
    fun_prop
  have hbody : IsConvexBody (pointHull C x) :=
    ⟨pointHull_convex hC.convex x, hcompact,
      hC.interior_nonempty.mono (interior_mono hCF)⟩
  refine ⟨hbody, hCF, ?_, ?_⟩
  · rintro y ⟨⟨t, c⟩, ⟨⟨ht0, ht1⟩, hc⟩, rfl⟩
    change (1 - t) • x + t • c ∈ Q'
    exact hQ.convex hx (hsub hc) (sub_nonneg.mpr ht1) ht0
      (sub_add_cancel 1 t)
  · obtain ⟨c, hc⟩ := hC.nonempty
    refine ⟨(0, c), ⟨⟨le_rfl, zero_le_one⟩, hc⟩, ?_⟩
    simp

private lemma exists_expand_mem {n : ℕ} {F : Set (Euc n)}
    {y : Euc n} (hy : y ∈ interior F) :
    ∃ ε : ℝ, 0 < ε ∧ (1 + ε) • y ∈ F := by
  let f : ℝ → Euc n := fun t => (1 + t) • y
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hm : (0 : ℝ) ∈ f ⁻¹' interior F := by
    change (1 + (0 : ℝ)) • y ∈ interior F
    simpa using hy
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_interior.preimage hf) 0 hm
  have ht : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hmem : (1 + r / 2) • y ∈ interior F := hball ht
  exact ⟨r / 2, half_pos hr, interior_subset hmem⟩

private lemma interior_of_weighted_eq {n : ℕ} {C : Set (Euc n)}
    (hC : Convex ℝ C) (h0 : (0 : Euc n) ∈ interior C)
    {c z : Euc n} (hc : c ∈ C) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hz : (a + b) • z = a • c) :
    z ∈ interior C := by
  let f : Euc n → Euc n := fun p => b⁻¹ • ((a + b) • p - a • c)
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hab : 0 < a + b := add_pos_of_nonneg_of_pos ha hb
  have hsub : f ⁻¹' interior C ⊆ C := by
    intro p hp
    have hfp : f p ∈ C :=
      interior_subset (show f p ∈ interior C from hp)
    have heq : a • c + b • f p = (a + b) • p := by
      unfold f
      rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
      abel
    have hmem := normalized_sum_mem hC hc hfp ha hb.le hab
    rw [heq, smul_smul, inv_mul_cancel₀ hab.ne', one_smul] at hmem
    exact hmem
  have hz' : z ∈ f ⁻¹' interior C := by
    change f z ∈ interior C
    simpa [f, hz] using h0
  exact interior_maximal hsub (isOpen_interior.preimage hf) hz'

private lemma illuminates_of_pointHull {n : ℕ} {C : Set (Euc n)}
    (hC : Convex ℝ C) (h0 : (0 : Euc n) ∈ interior C)
    {x v : Euc n} (h : Illuminates (pointHull C x) v x) :
    Illuminates C v x := by
  rcases h with ⟨hv, s, hs, hy⟩
  obtain ⟨ε, hε, hmem⟩ := exists_expand_mem hy
  rcases hmem with ⟨⟨t, c⟩, ⟨ht, hc⟩, heq⟩
  change (1 - t) • x + t • c = (1 + ε) • (x + s • v) at heq
  have ht0 : 0 ≤ t := ht.1
  have hpos : 0 < t + ε := add_pos_of_nonneg_of_pos ht0 hε
  have hstep : 0 < (t + ε)⁻¹ * ((1 + ε) * s) :=
    mul_pos (inv_pos.mpr hpos) (mul_pos (add_pos zero_lt_one hε) hs)
  refine ⟨hv, (t + ε)⁻¹ * ((1 + ε) * s), hstep, ?_⟩
  refine interior_of_weighted_eq hC h0 (show c ∈ C from hc) ht0 hε ?_
  calc
    (t + ε) • (x + ((t + ε)⁻¹ * ((1 + ε) * s)) • v) =
        (1 + ε) • (x + s • v) - (1 - t) • x := by
      rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hpos.ne',
        one_mul]
      module
    _ = t • c := by
      rw [← heq]
      abel

theorem universal_core_iff {n : ℕ} (hn : 0 < n) {C Q' : Set (Euc n)}
    (hC : IsConvexBody C) (h0 : (0 : Euc n) ∈ interior C)
    (hQ : IsConvexBody Q') (hsub : C ⊆ Q')
    {V : Finset (Euc n)} (hv : (0 : Euc n) ∉ V) :
    universal {F | IsConvexBody F ∧ C ⊆ F ∧ F ⊆ Q'} V ↔ IlluminatesSet C V Q' := by
  constructor
  · intro h x hx
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨hF, hCF, hFQ, hxF⟩ := pointHull_spec hC hQ hsub hx
    have hb : IlluminatesSet (pointHull C x) V (frontier (pointHull C x)) :=
      h.2 (pointHull C x) ⟨hF, hCF, hFQ⟩
    have hext : IlluminatesSet (pointHull C x) V
        ((pointHull C x).extremePoints ℝ) := by
      intro p hp
      exact hb p (hF.extremePoints_subset_frontier hp)
    obtain ⟨v, hvV, hvF⟩ :=
      illuminates_of_illuminates_extremePoints hF hext x hxF
    exact ⟨v, hvV, illuminates_of_pointHull hC.convex h0 hvF⟩
  · intro h
    refine ⟨hv, ?_⟩
    intro F hF x hx
    rcases hF with ⟨hbody, hCF, hFQ⟩
    obtain ⟨v, hvV, hv0, s, hs, hy⟩ :=
      h x (hFQ (hbody.frontier_subset hx))
    exact ⟨v, hvV, hv0, s, hs, interior_mono hCF hy⟩

end NearCube
