-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LocalData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {w v : Word n} {i j : Fin n} {x y p : Euc n}
  {r a A h δ γ η C q β B g : ℝ}

private lemma guard_scalar {c R m : ℝ} (t : ℝ)
    (hb : (m < 0 ∧ -R < c ∧ c ≤ R) ∨ (0 < m ∧ -R ≤ c ∧ c < R)) :
    c * t ≤ R * |t| ∧ (c * t = R * |t| → m * t ≤ 0) := by
  rcases hb with ⟨hm, hlo, hhi⟩ | ⟨hm, hlo, hhi⟩
  · rcases lt_or_ge t 0 with ht | ht
    · have hlt : c * t < R * |t| := by
        simpa only [abs_of_neg ht, neg_mul, mul_neg] using
          mul_lt_mul_of_neg_right hlo ht
      exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩
    · rw [abs_of_nonneg ht]
      exact ⟨mul_le_mul_of_nonneg_right hhi ht,
        fun _ => mul_nonpos_of_nonpos_of_nonneg hm.le ht⟩
  · rcases le_or_gt t 0 with ht | ht
    · refine ⟨?_, fun _ => mul_nonpos_of_nonneg_of_nonpos hm.le ht⟩
      simpa only [abs_of_nonpos ht, neg_mul, mul_neg] using
        mul_le_mul_of_nonpos_right hlo ht
    · rw [abs_of_pos ht]
      have hlt := mul_lt_mul_of_pos_right hhi ht
      exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩

private lemma guard_sum_eq {f g : Coords n}
    (hle : ∀ l, f l ≤ g l) (hs : (∑ l, g l) ≤ ∑ l, f l) (l : Fin n) :
    f l = g l := by
  by_contra hne
  have hlt : (∑ k, f k) < ∑ k, g k :=
    Finset.sum_lt_sum (fun k _ => hle k)
      ⟨l, Finset.mem_univ l, lt_of_le_of_ne (hle l) hne⟩
  exact (not_lt_of_ge hs) hlt

theorem core_guard (hK : IsConvexBody K) (hc : supportedCore K r a)
    (hr : 0 < r) (hr' : r < 1) (ha : 0 ≤ a) (hA : A < 1) (hh : 0 < h)
    (hd : δ ≤ 2*r + a - 1 - h) (hx : x ∈ frontier K)
    (ht : blocksTest K w x i j A h) : guardStep K w x i j r A δ := by
  let m := singleTest i j A h
  have hmj : m j = -h := by
    simp [m, singleTest]
  have hneg : m j < 0 := by
    linarith only [hmj, hh]
  have hne : inward w m ≠ 0 := by
    intro he
    have hz := congrArg (fun z : Euc n => z j) he
    change -(signedVertex w j * m j) = (0 : ℝ) at hz
    have hv : signedVertex w j ≠ 0 := by
      change (if w j then (1 : ℝ) else -1) ≠ 0
      split <;> norm_num
    exact (neg_ne_zero.mpr (mul_ne_zero hv hneg.ne)) hz
  obtain ⟨u, hu, hs, hm⟩ := missed_functional hK hx hne ht
  intro y hy T hT
  let D : Coords n := fun l => depth w x l + T * (depth w x l - depth w y l)
  change r - δ ≤ D j → D j ≤ r →
    (∀ l, l ≠ j → (if l = i then A else 0) - r < D l ∧
      D l ≤ (if l = i then A else 0) + r) → False
  intro hjlo hjhi hoff
  let c : Coords n := fun l => 1 - D l - m l
  let R : Coords n := fun l => r + (if l = j then a else 0)
  have hb : ∀ l, (m l < 0 ∧ -(R l) < c l ∧ c l ≤ R l) ∨
      (0 < m l ∧ -(R l) ≤ c l ∧ c l < R l) := by
    intro l
    by_cases hlj : l = j
    · subst l
      left
      refine ⟨hneg, ?_⟩
      simp only [c, R, eq_self, ite_true, hmj]
      constructor <;> linarith only [hjlo, hjhi, hd, ha, hh]
    · right
      obtain ⟨hlo, hhi⟩ := hoff l hlj
      have hml : m l = 1 - (if l = i then A else 0) := by
        simp only [m, singleTest, ite_eq_right hlj]
        split <;> ring
      have hlt : (if l = i then A else 0) < 1 := by
        split
        · exact hA
        · exact zero_lt_one
      simp only [c, R, ite_eq_right hlj, add_zero, hml]
      exact ⟨sub_pos.mpr hlt, by linarith only [hhi], by linarith only [hlo]⟩
  have hrad : (∑ l, R l * |u l|) = r * (∑ l, |u l|) + a * |u j| := by
    have hterm (l : Fin n) :
        R l * |u l| = r * |u l| + (if l = j then a * |u j| else 0) := by
      by_cases hl : l = j
      · subst l
        simp [R, add_mul]
      · simp [R, hl]
    simp only [hterm, Finset.sum_add_distrib]
    rw [← Finset.mul_sum]
    simp
  have hsum : (∑ l, c l * u l) + (∑ l, m l * u l) =
      (∑ l, (1 - depth w x l) * u l) -
      T * (∑ l, (depth w x l - depth w y l) * u l) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro l _
    dsimp only [c, D]
    ring
  have hbound : (∑ l, R l * |u l|) ≤
      (∑ l, c l * u l) + (∑ l, m l * u l) := by
    rw [hrad, hsum]
    have hstep := mul_nonpos_of_nonneg_of_nonpos hT (hs y hy)
    linarith only [hc w x u hs j, hstep]
  have hpoint (l : Fin n) :
      c l * u l ≤ R l * |u l| ∧
        (c l * u l = R l * |u l| → m l * u l ≤ 0) :=
    guard_scalar (u l) (hb l)
  have hle : ∀ l, c l * u l ≤ R l * |u l| :=
    fun l => (hpoint l).1
  have hup : (∑ l, c l * u l) ≤ ∑ l, R l * |u l| :=
    Finset.sum_le_sum fun l _ => hle l
  have hrev : (∑ l, R l * |u l|) ≤ ∑ l, c l * u l := by
    linarith only [hbound, hm]
  have heq : ∀ l, c l * u l = R l * |u l| :=
    guard_sum_eq hle hrev
  have hmul : ∀ l, m l * u l ≤ 0 :=
    fun l => (hpoint l).2 (heq l)
  have hzero : (∑ _l : Fin n, (0 : ℝ)) ≤ ∑ l, m l * u l := by
    rw [Finset.sum_const_zero]
    linarith only [hbound, hup]
  apply hu
  funext l
  have hz : m l * u l = 0 := guard_sum_eq hmul hzero l
  have hn : m l ≠ 0 := by
    rcases hb l with hleft | hright
    · exact hleft.1.ne
    · exact hright.1.ne'
  exact (mul_eq_zero.mp hz).resolve_left hn

end NearCube
