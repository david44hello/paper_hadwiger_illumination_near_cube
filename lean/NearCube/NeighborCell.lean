-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x z : Euc n} {i j : Fin n}

private lemma neighbor_trim_bound (hp : smallPerturb r ε) (ha' : A ≤ 2*(1-r)) :
    trim r A ε ≤ 2*(1-r)-ε := by
  rcases hp with ⟨hr, hr1, he, he', he''⟩
  have hd : 0 < 2*(1-r) := by linarith
  have hf : 0 ≤ 1 - ε / (2*(1-r)) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hd).mpr
    linarith
  unfold trim
  calc
    _ ≤ (1 - ε / (2*(1-r))) * (2*(1-r)) :=
      mul_le_mul_of_nonneg_left ha' hf
    _ = 2*(1-r)-ε := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hd.ne']

private lemma neighbor_trim_step (hp : smallPerturb r ε) (ha' : A ≤ 2*(1-r))
    {b : ℝ} (hb : b ≤ 2-r) :
    b - (1-ε)*(b - trim r A ε) < r := by
  have ht := neighbor_trim_bound hp ha'
  rcases hp with ⟨hr, hr1, he, he', he''⟩
  have hR : 0 < 1-ε := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hb he.le
  have h₂ := mul_le_mul_of_nonneg_left ht hR.le
  have h₃ := mul_lt_mul_of_pos_left he' he
  linarith only [hr, h₁, h₂, h₃]

private lemma neighbor_flipped_step (hp : smallPerturb r ε)
    {b d : ℝ} (hd : d ≤ 2) (hj : r+2*ε^2 < d) :
    |b - d - (1-ε) * (-((2-r-b)/(1-ε) + ε^2))| < r := by
  rcases hp with ⟨hr, hr1, he, he', he''⟩
  have hR : 0 < 1-ε := by linarith
  have hdiv : (1-ε) * ((2-r-b)/(1-ε)) = 2-r-b := by
    rw [mul_comm, div_mul_cancel₀ _ hR.ne']
  rw [mul_neg, mul_add, hdiv]
  apply abs_lt.mpr
  constructor
  · have hpos := mul_pos hR (pow_pos he 2)
    linarith only [hd, hpos]
  · have hpos := mul_pos (show 0 < 1+ε by linarith) (pow_pos he 2)
    linarith only [hr, hj, hpos]

private lemma neighbor_other_step (hp : smallPerturb r ε)
    {b d : ℝ} (hb : r ≤ b ∧ b ≤ 2-r)
    (hd : 0 ≤ d) (ho : d ≤ 2*(1-r)+ε^2) :
    |b - d - (1-ε)*b| < r := by
  rcases hp with ⟨hr, hr1, he, he', he''⟩
  have heb : ε < b := by linarith only [hr, he'', hb.1]
  have hb₂ : b ≤ 2 := by linarith only [hr, hb.2]
  apply abs_lt.mpr
  constructor
  · have hlow := mul_lt_mul_of_pos_left heb he
    linarith only [hr, ho, hlow]
  · have hupp := mul_le_mul_of_nonneg_left hb₂ he.le
    linarith only [hr, he'', hd, hupp]

theorem neighbor_cell (hp : smallPerturb r ε) (hin : box z r ⊆ K)
    (hout : K ⊆ Q n) (hx : x ∈ frontier K) (hxK : x ∈ K)
    (hc : ∀ l, r ≤ depth w z l ∧ depth w z l ≤ 2-r)
    (ha : 0 ≤ A) (ha' : A ≤ 2*(1-r)) (hji : j ≠ i)
    (hj : r+2*ε^2 < depth w x j)
    (ho : ∀ l, l ≠ i → l ≠ j → depth w x l ≤ 2*(1-r)+ε^2)
    (h : missesAt K w z r i A ε x) :
    r + depth w z i - depth w x i ≤ (1-ε)*(depth w z i - trim r A ε) := by
  by_contra! hi
  have hR : 0 < 1-ε := by
    linarith only [hp.2.2.2.2]
  apply h j hji
  refine step_box (w := w) (m := perturbed w z r i j A ε) hin hx hR ?_
  intro l
  have hd := depth_in_cube hout hxK w l
  by_cases hlj : l = j
  · subst l
    unfold perturbed
    rw [if_pos (rfl : j = j)]
    exact neighbor_flipped_step hp hd.2 hj
  · by_cases hli : l = i
    · subst l
      unfold perturbed
      rw [if_neg hlj, if_pos (rfl : i = i)]
      apply abs_lt.mpr
      constructor
      · linarith only [hi]
      · have hstep := neighbor_trim_step hp ha' (hc i).2
        linarith only [hstep, hd.1]
    · simp only [perturbed, if_neg hlj, if_neg hli, sub_zero]
      exact neighbor_other_step hp (hc l) hd.1 (ho l hli hlj)

end NearCube
