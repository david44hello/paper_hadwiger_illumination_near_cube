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

theorem slab_vertices (hw : lightWeights w) (hs : balancedSlabs w S) (p : ℝ) :
    (omissions (slabs w S (1-2*p))).card ≤ 8 * weightCount w p := by
  let E := Finset.univ.filter (fun A : Finset (Fin n) => (∑ i ∈ A, w i) < p)
  let sign : Bool → ℝ := fun t => if t then 1 else -1
  let f : (Four × Bool) × Finset (Fin n) → Word n := fun q i =>
    decide (sign q.1.2 * S q.1.1 i * (if i ∈ q.2 then -1 else 1) = 1)
  have hsub : omissions (slabs w S (1-2*p)) ⊆
      ((Finset.univ : Finset (Four × Bool)) ×ˢ E).image f := by
    intro v hv
    have hq : signedVertex v ∈ Q n := by
      intro i
      change |(if v i then (1:ℝ) else -1) - 0| ≤ 1
      split <;> norm_num
    have hx : ¬ ∀ a, |form (slabRow w S a) (signedVertex v)| ≤ 1-2*p :=
      fun h => (Finset.mem_filter.mp hv).2 ⟨hq,h⟩
    push Not at hx
    obtain ⟨a,ha⟩ := hx
    obtain ⟨t,ht⟩ : ∃ t : Bool, 1-2*p < sign t * form (slabRow w S a) (signedVertex v) := by
      rw [lt_abs] at ha
      rcases ha with h | h
      · exact ⟨true,by simpa [sign]⟩
      · exact ⟨false,by simp [sign]; linarith⟩
    let σ : Fin n → ℝ := fun i => sign t * S a i
    have hσ (i) : σ i = 1 ∨ σ i = -1 := by
      have hh : |σ i| = 1 := by
        rw [show σ i = sign t * S a i from rfl,abs_mul,hs.1]
        cases t <;> norm_num [sign]
      exact (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hh
    let A := Finset.univ.filter (fun i => σ i ≠ signedVertex v i)
    have he (i : Fin n) : signedVertex v i = σ i * (if i ∈ A then -1 else 1) := by
      rcases hσ i with h | h <;> cases hv : v i <;>
        simp [A,h,signedVertex,hv] <;> norm_num
    have hm : A ∈ E := by
      have hval : sign t * form (slabRow w S a) (signedVertex v) = 1 - 2*∑ i ∈ A, w i := by
        have hterm (i : Fin n) : sign t * (slabRow w S a i * signedVertex v i) =
            w i - 2 * (if i ∈ A then w i else 0) := by
          rw [he,slabRow]
          have hh : (sign t * S a i)^2 = 1 := by
            change (σ i)^2 = 1
            rcases hσ i with h | h <;> rw [h] <;> norm_num
          change sign t * (w i * S a i * (sign t * S a i * _)) = _
          split_ifs
          · linear_combination -w i * hh
          · linear_combination w i * hh
        rw [form_apply,Finset.mul_sum]
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib,hw.2.1,← Finset.mul_sum,← Finset.sum_filter]
        simp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith⟩
    refine Finset.mem_image.mpr ⟨((a,t),A),Finset.mem_product.mpr ⟨Finset.mem_univ _,hm⟩,?_⟩
    funext i
    change decide (σ i * (if i ∈ A then -1 else 1) = 1) = v i
    rw [← he i]
    cases hv : v i <;> norm_num [signedVertex,hv]
  apply (Finset.card_le_card hsub).trans
  apply Finset.card_image_le.trans
  rw [Finset.card_product]
  change _ * E.card ≤ 8 * E.card
  simp [Four]

end NearCube
