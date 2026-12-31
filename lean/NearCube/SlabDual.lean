-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SlabData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {w : Coords n} {S : SlabSigns n} {b μ p : ℝ}
  {M : Euc n ≃ₗ[ℝ] Euc n} {D : Fin n → Four → ℝ}

def dualColumn (w : Coords n) (S : SlabSigns n) (M : Euc n ≃ₗ[ℝ] Euc n)
    (j : Fin n) (a : Four) : ℝ :=
  form (slabRow w S a) (M.symm (EuclideanSpace.single j 1))

private theorem dual_expansion (w : Coords n) (S : SlabSigns n)
    (M : Euc n ≃ₗ[ℝ] Euc n) (a : Four) (x : Euc n) :
    form (slabRow w S a) (M.symm x) = ∑ j, dualColumn w S M j a * x j := by
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hx : (∑ j, x j • EuclideanSpace.single j (1:ℝ)) = x := by
    simpa [e, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_apply] using e.sum_repr x
  conv_lhs => rw [← hx,map_sum,map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul,map_smul,smul_eq_mul,mul_comm]; rfl

/-- A strict improvement of the inner scale forces total column mass below four. -/
theorem dual_mass (hμ : 0 < μ) (hb : b < μ)
    (hi : box 0 μ ⊆ M '' slabs w S b) :
    (∑ j, mass4 (dualColumn w S M j)) < 4 := by
  have ht (a : Four) : (∑ j, |dualColumn w S M j a|) < 1 := by
    let x : Euc n := WithLp.toLp 2 fun j => if 0 ≤ dualColumn w S M j a then μ else -μ
    have hx : x ∈ box 0 μ := by
      intro j
      change |(if 0 ≤ dualColumn w S M j a then μ else -μ) - 0| ≤ μ
      split <;> simp [abs_of_pos hμ]
    have hm : M.symm x ∈ slabs w S b := by
      obtain ⟨y,hy,he⟩ := hi hx
      rwa [← he,M.symm_apply_apply]
    have hu := (abs_le.mp (hm.2 a)).2
    rw [dual_expansion] at hu
    have he : (∑ j, dualColumn w S M j a * x j) = μ * ∑ j, |dualColumn w S M j a| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : 0 ≤ dualColumn w S M j a
      · simp [x,h,abs_of_nonneg h,mul_comm]
      · simp [x,h,abs_of_neg (not_le.mp h),mul_comm]
    rw [he] at hu
    apply (mul_lt_mul_iff_right₀ hμ).mp
    rw [mul_one]
    exact hu.trans_lt hb
  unfold mass4
  rw [Finset.sum_comm]
  have hx := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ => ht a)
  simpa [Four] using hx

/-- Total pairing is unchanged when the four correction terms sum to zero. -/
theorem dual_pair (hw : lightWeights w) (hs : balancedSlabs w S)
    (M : Euc n ≃ₗ[ℝ] Euc n) (hD : ∀ i, adjustment (D i)) :
    (∑ j, M (testVector S D (dualColumn w S M j)) j) = 4 := by
  let B : Four → Euc n := fun a => WithLp.toLp 2 (fun i => testColumn S D i a)
  have hv (q : Four → ℝ) :
      testVector S D q = ∑ a, q a • B a := by
    ext i
    let π : Euc n →ₗ[ℝ] ℝ :=
      { toFun := fun z => z i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change (∑ a, q a * testColumn S D i a) = π (∑ a, q a • B a)
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul]; rfl
  have he (j : Fin n) :
      M (testVector S D (dualColumn w S M j)) j =
        ∑ a, dualColumn w S M j a * M (B a) j := by
    let π : Euc n →ₗ[ℝ] ℝ :=
      { toFun := fun z => z j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change π (M (testVector S D (dualColumn w S M j))) = _
    rw [hv,map_sum,map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul,map_smul]; rfl
  simp_rw [he]
  rw [Finset.sum_comm]
  have ht (a : Four) :
      (∑ j, dualColumn w S M j a * M (B a) j) = form (slabRow w S a) (B a) := by
    rw [← dual_expansion,M.symm_apply_apply]
  simp_rw [ht,form_apply]
  rw [Finset.sum_comm]
  have hcol (i : Fin n) : (∑ a, slabRow w S a i * B a i) = 4 * w i := by
    have hh (a : Four) : slabRow w S a i * B a i = (1+0.445*D i a)*w i := by
      change w i * S a i * ((1+0.445*D i a)*S a i) = _
      have hsq : (S a i)^2 = 1 := by rw [← sq_abs,hs.1]; norm_num
      linear_combination (w i * (1+0.445*D i a)) * hsq
    have hz : (∑ a, D i a) = 0 := by
      obtain ⟨a,b,hh'⟩ := hD i
      simp [hh',Finset.sum_sub_distrib]
    simp_rw [hh]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum,hz]
    norm_num [Four]
  simp_rw [hcol]
  rw [← Finset.mul_sum,hw.2.1,mul_one]

end NearCube
