-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Translation

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private lemma barrier_term_zero {f : Coords n} (hf : ∀ l, f l ≤ 0)
    (hsum : 0 ≤ ∑ l, f l) (l : Fin n) : f l = 0 := by
  have hle : -f l ≤ ∑ k, -f k :=
    Finset.single_le_sum (f := fun k => -f k)
      (fun k _ => neg_nonneg.mpr (hf k)) (Finset.mem_univ l)
  rw [Finset.sum_neg_distrib] at hle
  exact le_antisymm (hf l) (hsum.trans (neg_le_neg_iff.mp hle))

private lemma barrier_support {R t : ℝ} {c m u : Coords n}
    (ht : 0 < t) (hne : u ≠ 0)
    (hcj : -R < c j ∧ c j ≤ R)
    (hc : ∀ l, l ≠ j → -R ≤ c l ∧ c l < R)
    (hmj : m j ≤ 0) (hm : ∀ l, l ≠ j → 0 < m l)
    (hmiss : ∑ l, m l * u l ≤ 0)
    (hbound : R * (∑ l, |u l|) ≤
      (∑ l, c l * u l) + t * (∑ l, m l * u l)) :
    0 < u j ∧ ∀ l, l ≠ j → u l = 0 := by
  have hb : ∀ l, -R ≤ c l ∧ c l ≤ R := by
    intro l
    by_cases hl : l = j
    · subst l
      exact ⟨hcj.1.le, hcj.2⟩
    · exact ⟨(hc l hl).1, (hc l hl).2.le⟩
  have hle : ∀ l, c l * u l - R * |u l| ≤ 0 := by
    intro l
    apply sub_nonpos.mpr
    rcases le_total 0 (u l) with h | h
    · rw [abs_of_nonneg h]
      exact mul_le_mul_of_nonneg_right (hb l).2 h
    · rw [abs_of_nonpos h, mul_neg, ← neg_mul]
      exact mul_le_mul_of_nonpos_right (hb l).1 h
  have hsum : (∑ l, c l * u l) ≤ R * (∑ l, |u l|) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun l _ => sub_nonpos.mp (hle l))
  have hm0 : 0 ≤ ∑ l, m l * u l := by
    by_contra! hneg
    have htneg := mul_neg_of_pos_of_neg ht hneg
    linarith only [htneg, hsum, hbound]
  have heq : ∀ l, c l * u l - R * |u l| = 0 := by
    refine barrier_term_zero (f := fun l => c l * u l - R * |u l|) hle ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have htm := mul_nonpos_of_nonneg_of_nonpos ht.le hmiss
    linarith only [htm, hbound]
  have huj : 0 ≤ u j := by
    by_contra! hneg
    have he := sub_eq_zero.mp (heq j)
    rw [abs_of_neg hneg, mul_neg, ← neg_mul] at he
    exact (mul_lt_mul_of_neg_right hcj.1 hneg).ne he
  have hu : ∀ l, l ≠ j → u l ≤ 0 := by
    intro l hl
    by_contra! hpos
    have he := sub_eq_zero.mp (heq l)
    rw [abs_of_pos hpos] at he
    exact (mul_lt_mul_of_pos_right (hc l hl).2 hpos).ne he
  have hmnonpos : ∀ l, m l * u l ≤ 0 := by
    intro l
    by_cases hl : l = j
    · subst l
      exact mul_nonpos_of_nonpos_of_nonneg hmj huj
    · exact mul_nonpos_of_nonneg_of_nonpos (hm l hl).le (hu l hl)
  have hoff : ∀ l, l ≠ j → u l = 0 := by
    intro l hl
    have hzero := barrier_term_zero (f := fun k => m k * u k) hmnonpos hm0 l
    exact (mul_eq_zero.mp hzero).resolve_left (hm l hl).ne'
  refine ⟨lt_of_le_of_ne huj ?_, hoff⟩
  intro he
  apply hne
  funext l
  by_cases hl : l = j
  · subst l
    exact he.symm
  · exact hoff l hl

theorem barrier_of_test (hK : K ⊆ Q n) (ht : tight K) (hr : 2/3 ≤ r) (hr' : r < 1)
    (hz : ∀ l, r ≤ depth w z l ∧ depth w z l ≤ 2-r)
    {A : ℝ} (hA : 0 ≤ A) (hA' : A < 2*(1-r)) (hx : x ∈ K)
    {u : Coords n} (hne : u ≠ 0)
    (hs : ∀ y ∈ K, ∑ l, (depth w x l - depth w y l)*u l ≤ 0)
    (hbox : r * (∑ l, |u l|) ≤ ∑ l, (depth w z l - depth w x l)*u l)
    (hmiss : ∑ l, edgeTest w z r i j A l * u l ≤ 0) :
    barrier K w r i j A x := by
  unfold barrier
  intro y hy t ht0 ht1 D hlo hhi hoff
  let m : Coords n := edgeTest w z r i j A
  let c : Coords n := fun l => t * (depth w z l - m l) - D l
  have hmj : m j = depth w z j - (2-r) := by
    simp [m, edgeTest]
  have hml : ∀ l, l ≠ j →
      m l = depth w z l - (if l = i then A else 0) := by
    intro l hl
    simp [m, edgeTest, hl]
  have hmj' : m j ≤ 0 := by
    rw [hmj]
    exact sub_nonpos.mpr (hz j).2
  have hm' : ∀ l, l ≠ j → 0 < m l := by
    intro l hl
    rw [hml l hl]
    split <;> linarith only [(hz l).1, hr, hA']
  have hcj : -(t*r) < c j ∧ c j ≤ t*r := by
    have he : c j = t * (2-r) - D j := by
      dsimp only [c]
      rw [hmj]
      ring
    rw [he]
    have hpos := mul_pos ht0 (sub_pos.mpr hr')
    constructor <;> linarith only [hlo, hhi, hpos]
  have hc : ∀ l, l ≠ j → -(t*r) ≤ c l ∧ c l < t*r := by
    intro l hl
    have hb : ((if l = i then A else 0) - r)*t < D l ∧
        D l ≤ ((if l = i then A else 0) + r)*t := hoff l hl
    have he : c l = t * (if l = i then A else 0) - D l := by
      dsimp only [c]
      rw [hml l hl]
      ring
    rw [he]
    constructor <;> linarith only [hb.1, hb.2]
  have hsplit :
      (∑ l, c l * u l) + t * (∑ l, m l * u l) =
        t * (∑ l, (depth w z l - depth w x l)*u l) -
        (1-t) * (∑ l, (depth w x l - depth w y l)*u l) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [c, D]
    ring
  have hbound : t*r * (∑ l, |u l|) ≤
      (∑ l, c l * u l) + t * (∑ l, m l * u l) := by
    rw [hsplit]
    have hb := mul_le_mul_of_nonneg_left hbox ht0.le
    have hy' := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) (hs y hy)
    linarith only [hb, hy']
  obtain ⟨huj, hu⟩ := barrier_support (R := t*r) (t := t)
    (c := c) (m := m) (u := u) (j := j)
    ht0 hne hcj hc hmj' hm' hmiss hbound
  obtain ⟨q, hq, hqj⟩ := depth_at_facet ht w j
  have hsq : (depth w x j - depth w q j) * u j ≤ 0 := by
    calc
      _ = ∑ l, (depth w x l - depth w q l) * u l := by
        symm
        apply Finset.sum_eq_single j
        · intro l _ hl
          rw [hu l hl, mul_zero]
        · simp
      _ ≤ 0 := hs q hq
  rw [hqj, sub_zero] at hsq
  have hpos : 0 < 2*(1-r)*t :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr hr')) ht0
  have hDj : 0 < D j := lt_of_lt_of_le hpos hlo
  have hxj : 0 < depth w x j := by
    dsimp only [D] at hDj
    have hyj := mul_nonneg (sub_nonneg.mpr ht1) (depth_in_cube hK hy w j).1
    linarith only [hDj, hyj]
  exact (not_le_of_gt (mul_pos hxj huj)) hsq

end NearCube
