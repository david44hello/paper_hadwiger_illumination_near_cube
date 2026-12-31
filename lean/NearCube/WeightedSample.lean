-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.RateCross

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {α β : Type} [Fintype α] {M : ℕ} {f : α → ℝ} {B : Finset β} {p r : ℝ}

theorem no_draw (hf : ∀ v, 0 ≤ f v) (ht : ∑ v, f v = 1)
    (H : α → Prop) (hp : p ≤ ∑ v, if H v then f v else 0) :
    (∑ X : Fin M → α, if ∀ i, ¬H (X i) then arrayMass (fun _ => f) X else 0)
      ≤ Real.exp (-(M*p)) := by
  let g := fun v => if H v then 0 else f v
  have he (X : Fin M → α) :
      (if ∀ i, ¬H (X i) then arrayMass (fun _ => f) X else 0) = ∏ i, g (X i) := by
    split
    · rename_i h
      exact Finset.prod_congr rfl fun i _ => (ite_eq_right (h i)).symm
    rename_i h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (show g (X i) = 0 from ite_eq_left hi)).symm
  have hsum : (∑ v, g v) + (∑ v, if H v then f v else 0) = 1 := by
    rw [← Finset.sum_add_distrib,← ht]
    exact Finset.sum_congr rfl fun v _ => by unfold g; split <;> simp
  have h1 : ∑ v, g v ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have h2 : 0 ≤ ∑ v, g v := Finset.sum_nonneg (fun v _ => by unfold g; split; exact le_rfl; exact hf _)
  rw [Finset.sum_congr rfl (fun X _ => he X),← Fintype.prod_sum (fun (_ : Fin M) => g),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,← mul_neg,Real.exp_natCast_mul]
  exact pow_le_pow_left₀ h2 h1 _

theorem weighted_sample (hf : ∀ v, 0 ≤ f v) (ht : ∑ v, f v = 1)
    (H : β → α → Prop) (hp : ∀ b ∈ B, p ≤ ∑ v, if H b v then f v else 0)
    (hb : (B.card:ℝ) < Real.exp (M*p)) :
    ∃ X : Fin M → α, ∀ b ∈ B, ∃ i, H b (X i) := by
  by_contra! hn
  let P : Fin M → α → ℝ := fun _ => f
  let G := fun b (X : Fin M → α) => if ∀ i, ¬ H b (X i) then arrayMass P X else 0
  have hu (X) : arrayMass P X ≤ ∑ b ∈ B, G b X := by
    have h0 := array_nonneg (P := P) (fun _ => hf) X
    obtain ⟨b,hb,h⟩ := hn X
    have he : G b X = arrayMass P X := ite_eq_left h
    exact he.ge.trans (Finset.single_le_sum (f := fun b => G b X)
      (fun b _ => by unfold G; split <;> first | exact h0 | exact le_rfl) hb)
  have hh : (∑ X, arrayMass P X) = 1 := by
    unfold arrayMass
    rw [← Fintype.prod_sum P]
    simp [P,ht]
  have h := Finset.sum_le_sum (s := Finset.univ) fun X _ => hu X
  rw [hh,Finset.sum_comm] at h
  have h1 := h.trans (Finset.sum_le_sum (fun b hb => no_draw (M := M) hf ht (H b) (hp b hb)))
  rw [Finset.sum_const,nsmul_eq_mul,Real.exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _),one_mul] at h1
  exact hb.not_ge h1

end NearCube
