-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α] [DecidableEq β]
  {A : Finset α} {B : Finset β} {r : ℝ}

theorem product_failure (ha : A.Nonempty) (U : ι → Finset α) (hs : ∀ i, U i ⊆ A)
    (hr : r * A.card ≤ ∑ i, ((U i).card:ℝ)) :
    ((Fintype.piFinset fun i => A \ U i).card:ℝ) ≤
      (A.card:ℝ)^(Fintype.card ι) * Real.exp (-r) := by
  have hp : (0:ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr ha
  let f := fun i => -((U i).card:ℝ) / A.card
  have h (i) : ((A \ U i).card:ℝ) ≤ A.card * Real.exp (f i) := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f i)) hp.le
    have hh : (A.card:ℝ) * f i = -((U i).card:ℝ) := by
      unfold f; field_simp
    rw [Finset.card_sdiff_of_subset (hs i),Nat.cast_sub (Finset.card_le_card (hs i))]
    linarith
  have he : (∑ i, f i) ≤ -r := by
    unfold f
    rw [← Finset.sum_div,Finset.sum_neg_distrib,div_le_iff₀ hp]; linarith
  rw [Fintype.card_piFinset,Nat.cast_prod]
  apply le_trans (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => h i))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← Real.exp_sum]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

theorem random_choice (ha : A.Nonempty) (U : β → ι → Finset α)
    (hs : ∀ b ∈ B, ∀ i, U b i ⊆ A)
    (hr : ∀ b ∈ B, r * A.card ≤ ∑ i, ((U b i).card:ℝ))
    (hb : (B.card:ℝ) < Real.exp r) :
    ∃ f : ι → α, (∀ i, f i ∈ A) ∧ ∀ b ∈ B, ∃ i, f i ∈ U b i := by
  let H (b) := Fintype.piFinset fun i => A \ U b i
  let L := Fintype.piFinset fun _ : ι => A
  have hp : (0:ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr ha
  have hlt : ((B.biUnion H).card:ℝ) < L.card := by
    calc
      _ ≤ ∑ b ∈ B, ((H b).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ B, (A.card:ℝ)^(Fintype.card ι) * Real.exp (-r) :=
        Finset.sum_le_sum fun b h => product_failure ha (U b) (hs b h) (hr b h)
      _ < Real.exp r * ((A.card:ℝ)^(Fintype.card ι) * Real.exp (-r)) := by
        rw [Finset.sum_const,nsmul_eq_mul]; exact mul_lt_mul_of_pos_right hb (by positivity)
      _ = (L.card:ℝ) := by
        rw [mul_left_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
        simp [L,Fintype.card_piFinset]
  have hn : ¬ L ⊆ B.biUnion H := fun h => hlt.not_ge (by exact_mod_cast Finset.card_le_card h)
  obtain ⟨f,hf,hh⟩ := Finset.not_subset.mp hn
  have hf' := Fintype.mem_piFinset.mp hf
  refine ⟨f,hf',?_⟩
  intro b h
  by_contra! hh'
  exact hh (Finset.mem_biUnion.mpr ⟨b,h,Fintype.mem_piFinset.mpr
    fun i => Finset.mem_sdiff.mpr ⟨hf' i,hh' i⟩⟩)

end NearCube
