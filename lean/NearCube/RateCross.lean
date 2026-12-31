-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.RateSwap

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {α : Type} [Fintype α] {m : ℕ} {T : ℝ}
  {X Y : Fin m → α} {P e : Fin m → α → ℝ}

theorem array_nonneg (h : ∀ i v, 0 ≤ P i v) (X : Fin m → α) : 0 ≤ arrayMass P X :=
  Finset.prod_nonneg (fun i _ => h i (X i))

theorem pair_total (f g : (Fin m → α) → ℝ) :
    (∑ p : (Fin m → α) × (Fin m → α), f p.1 * g p.2) = (∑ x, f x) * ∑ y, g y := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum Finset.univ g (f x)).symm

theorem swap_total (h : ∑ X, arrayMass P X = 1)
    (F : (Fin m → α) → Prop) (k : ℕ) :
    (∑ p : (Fin m → α) × (Fin m → α),
      if F (takePrefix k p.1 p.2) then arrayMass P p.1 * arrayMass P p.2 else 0) =
    ∑ X, if F X then arrayMass P X else 0 := by
  let g := fun X => if F X then arrayMass P X else 0
  let f := fun p : (Fin m → α) × (Fin m → α) => g p.1 * arrayMass P p.2
  have he : (∑ p, f p) = ∑ X, g X := (pair_total g (arrayMass P)).trans (by rw [h,mul_one])
  apply Eq.trans _ ((Equiv.sum_comp (swapPrefix (α := α) (m := m) k) f).trans he)
  refine Finset.sum_congr rfl fun p _ => ?_
  change _ = (if F (takePrefix k p.1 p.2) then arrayMass P (takePrefix k p.1 p.2) else 0) *
    arrayMass P (takePrefix k p.2 p.1)
  split <;> simp [swap_prefix_mass]

def belowCut (P e : Fin m → α → ℝ) (T : ℝ) :=
  ∑ X, if arrayCost e X ≤ T then arrayMass P X else 0

def inStrip (e : Fin m → α → ℝ) (T : ℝ) (X : Fin m → α) : Prop :=
  T-1 < arrayCost e X ∧ arrayCost e X ≤ T

theorem crossing_mass (hp : ∀ i v, 0 ≤ P i v) (h : ∑ X, arrayMass P X = 1)
    (hu : ∀ i v, 0 < P i v → 0 ≤ e i v ∧ e i v ≤ 1)
    (ht : belowCut P e T = 1/2) :
    1/4 ≤ (m:ℝ) * ∑ X, if inStrip e T X then arrayMass P X else 0 := by
  let f := fun X => if arrayCost e X ≤ T then arrayMass P X else 0
  let g := fun X => if arrayCost e X ≤ T then 0 else arrayMass P X
  have hf : ∑ X, f X = 1/2 := ht
  have hg : ∑ X, g X = 1/2 := by
    have hfg : (∑ X, f X) + ∑ X, g X = 1 := by
      rw [← Finset.sum_add_distrib,← h]
      exact Finset.sum_congr rfl fun X _ => by unfold f g; split <;> simp
    linarith
  have he := pair_total f g
  rw [hf,hg,show (1:ℝ)/2 * (1/2) = 1/4 by norm_num] at he
  let H := fun i : Fin m => fun p : (Fin m → α) × (Fin m → α) =>
    if inStrip e T (takePrefix i.val p.1 p.2) then arrayMass P p.1 * arrayMass P p.2 else 0
  have hl (p : (Fin m → α) × (Fin m → α)) : f p.1 * g p.2 ≤ ∑ i, H i p := by
    have hn (i) (_ : i ∈ Finset.univ) : 0 ≤ H i p := by
      unfold H
      split
      · exact mul_nonneg (array_nonneg hp _) (array_nonneg hp _)
      exact le_rfl
    have ha := Finset.sum_nonneg hn
    unfold f g
    split_ifs with h1 h2 <;> try simpa using ha
    have hb (X) (hx : arrayMass P X ≠ 0) (i) : 0 ≤ e i (X i) ∧ e i (X i) ≤ 1 :=
      hu i _ (lt_of_le_of_ne (hp i _) fun he => hx (Finset.prod_eq_zero (Finset.mem_univ i) he.symm))
    by_cases hx : arrayMass P p.1 = 0
    · simpa [hx] using ha
    by_cases hy : arrayMass P p.2 = 0
    · simpa [hy] using ha
    obtain ⟨i,hi⟩ := prefix_cross h1 (lt_of_not_ge h2) (fun i => (hb _ hx i).1)
      (fun i => (hb _ hy i).2)
    apply le_trans _ (Finset.single_le_sum (f := fun i => H i p) hn (Finset.mem_univ i))
    exact le_of_eq (ite_eq_left (show inStrip e T (takePrefix i.val p.1 p.2) from hi)).symm
  rw [← he]
  apply (Finset.sum_le_sum (fun p _ => hl p)).trans
  rw [Finset.sum_comm,Finset.sum_congr rfl (fun i _ => swap_total h (inStrip e T) i.val),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end NearCube
