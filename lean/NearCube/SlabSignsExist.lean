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

private theorem half_signs (hw : lightWeights w) (T : Finset (Fin n)) :
    ∃ u : Fin n → ℝ, (∀ i, |u i| = 1) ∧ |∑ i ∈ T, w i * u i| ≤ 1/4000 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,by simp,by norm_num⟩
  | @insert j T hj ih =>
    obtain ⟨u,hu,hh⟩ := ih
    let t := ∑ i ∈ T, w i * u i
    let a : ℝ := if 0 ≤ t then -1 else 1
    refine ⟨Function.update u j a,fun i => ?_,?_⟩
    · by_cases hi : i = j
      · subst i; simp only [Function.update_self]; unfold a; split <;> norm_num
      · simp [hi,hu]
    rw [Finset.sum_insert hj, Function.update_self]
    have he : (∑ i ∈ T, w i * Function.update u j a i) = t := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (show i ≠ j by rintro rfl; exact hj hi)]
    rw [he,abs_le]
    change |t| ≤ 1/4000 at hh
    rw [abs_le] at hh
    unfold a
    split <;> constructor <;> linarith [hw.1 j,hw.2.2 j]

theorem signs_exist (hw : lightWeights w) : ∃ S, balancedSlabs w S := by
  obtain ⟨u,hu,ht⟩ := half_signs hw Finset.univ
  let T := Finset.univ.filter (fun i => u i = 1)
  obtain ⟨v,hv,hv'⟩ := half_signs hw T
  obtain ⟨z,hz,hz'⟩ := half_signs hw Tᶜ
  let g : Fin n → ℝ := fun i => if i ∈ T then v i else z i
  have hg (i) : |g i| = 1 := by unfold g; split <;> simp [hv,hz]
  have hf (i : Fin n) (hi : i ∈ Tᶜ) : u i = -1 := by
    exact ((abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (hu i)).resolve_left (by simpa [T] using hi)
  have h1 : |∑ i, w i * g i| ≤ 0.01 := by
    have he : (∑ i, w i * g i) = (∑ i ∈ T, w i * v i) + ∑ i ∈ Tᶜ, w i * z i := by
      rw [← Finset.sum_add_sum_compl T]
      congr 1
      · exact Finset.sum_congr rfl fun i hi => by simp [g,hi]
      · exact Finset.sum_congr rfl fun i hi => by simp [g,Finset.mem_compl.mp hi]
    rw [he]
    apply (abs_add_le _ _).trans; linarith
  have h2 : |∑ i, w i * u i * g i| ≤ 0.01 := by
    have he : (∑ i, w i * u i * g i) = (∑ i ∈ T, w i * v i) - ∑ i ∈ Tᶜ, w i * z i := by
      rw [← Finset.sum_add_sum_compl T,sub_eq_add_neg,← Finset.sum_neg_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun i hi => by simp [g,hi,(Finset.mem_filter.mp hi).2]
      · exact Finset.sum_congr rfl fun i hi => by simp [g,Finset.mem_compl.mp hi,hf i hi]
    rw [he,abs_le]
    constructor <;> linarith [(abs_le.mp hv').1,(abs_le.mp hv').2,
      (abs_le.mp hz').1,(abs_le.mp hz').2]
  let S : SlabSigns n := ![fun _ => 1,u,g,fun i => u i*g i]
  have h0 : |∑ i, w i * u i| ≤ 0.01 := by linarith
  have huu (i) : u i * u i = 1 := by rw [← pow_two,← sq_abs,hu,one_pow]
  have hgg (i) : g i * g i = 1 := by rw [← pow_two,← sq_abs,hg,one_pow]
  have h3 : |∑ i, w i * u i * (u i * g i)| ≤ 0.01 := by
    have he (i) : w i * u i * (u i * g i) = w i * g i := by
      linear_combination w i * g i * huu i
    simp_rw [he]
    exact h1
  have h4 : |∑ i, w i * g i * (u i * g i)| ≤ 0.01 := by
    have he (i) : w i * g i * (u i * g i) = w i * u i := by
      linear_combination w i * u i * hgg i
    simp_rw [he]
    exact h0
  have hpair (a b : Four) (h : a < b) : |∑ i, w i * S a i * S b i| ≤ 0.01 := by
    fin_cases a <;> fin_cases b <;> first | exact (absurd h (by decide)) | simp [S] <;>
      first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | simpa only [mul_assoc] using h2
  refine ⟨S,fun a i => ?_,fun a b hab => ?_⟩
  · fin_cases a <;> simp [S,hu,hg,abs_mul]
  rcases hab.lt_or_gt with h | h
  · exact hpair _ _ h
  · simp_rw [mul_right_comm (w _) (S a _) (S b _)]
    exact hpair _ _ h

end NearCube
