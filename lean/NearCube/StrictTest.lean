-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private lemma strict_test_active {u V : Coords n}
    (hV : ∀ l, -r < V l ∧ V l ≤ r ∧ (V l = r → l = j))
    (hsum : (∑ l, r * |u l|) ≤ ∑ l, V l * u l)
    (l : Fin n) (hl : u l ≠ 0) : l = j ∧ 0 < u l := by
  have hle (k : Fin n) : V k * u k ≤ r * |u k| := by
    rcases le_total 0 (u k) with hk | hk
    · rw [abs_of_nonneg hk]
      exact mul_le_mul_of_nonneg_right (hV k).2.1 hk
    · rw [abs_of_nonpos hk, mul_neg, ← neg_mul]
      exact mul_le_mul_of_nonpos_right (hV k).1.le hk
  have hge : r * |u l| ≤ V l * u l := by
    by_contra! hlt
    apply not_lt_of_ge hsum
    exact Finset.sum_lt_sum (fun k _ => hle k) ⟨l, Finset.mem_univ l, hlt⟩
  rcases lt_or_gt_of_ne hl with hn | hp
  · rw [abs_of_neg hn, mul_neg, ← neg_mul] at hge
    exact (not_lt_of_ge hge (mul_lt_mul_of_neg_right (hV l).1 hn)).elim
  · rw [abs_of_pos hp] at hge
    have heq : V l = r := by
      apply le_antisymm (hV l).2.1
      by_contra! hlt
      exact not_lt_of_ge hge (mul_lt_mul_of_pos_right hlt hp)
    exact ⟨(hV l).2.2 heq, hp⟩

theorem strict_test (hpl : placed K z r) (hr : 2/3 ≤ r) (hr' : r < 1)
    (hx : x ∈ K) (hcell : endpointCell w z r i 0 x)
    {u : Coords n} (hne : u ≠ 0)
    (hs : ∀ y ∈ K, ∑ l, (depth w x l - depth w y l)*u l ≤ 0)
    (hbox : r * (∑ l, |u l|) ≤ ∑ l, (depth w z l - depth w x l)*u l)
    (hmiss : ∑ l, edgeTest w z r i j A l * u l ≤ 0)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (scale : ∀ b : ℝ, r ≤ b → b ≤ 2-r →
        0 < (1-t)*b ∧ (1-t)*b < r ∧
        (1-r)*b < b - t*(b-A) ∧ b - t*(b-A) < r) :
    depth w x j < r := by
  by_contra! hj
  have hrpos : 0 < r := by linarith only [hr]
  have hb := center_bounds hrpos.le hpl.2.1 hpl.2.2.1 w
  have hcap (l : Fin n) :
      depth w x l ≤ r + (1-r) * depth w z l := by
    by_cases hli : l = i
    · subst l
      exact hcell.1
    · have hd : depth w x l ≤ r := by
        simpa using hcell.2 l hli
      exact hd.trans (le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr hr'.le) (hrpos.le.trans (hb l).1)))
  let V : Coords n :=
    fun l => depth w z l - depth w x l - t * edgeTest w z r i j A l
  have hV : ∀ l, -r < V l ∧ V l ≤ r ∧ (V l = r → l = j) := by
    intro l
    by_cases hlj : l = j
    · subst l
      have hsmall : (1-r) * depth w z j < r := by
        obtain ⟨_, _, hlow, hupp⟩ := scale _ (hb j).1 (hb j).2
        exact hlow.trans hupp
      have h0 : 0 ≤ t * ((2-r) - depth w z j) :=
        mul_nonneg ht.le (sub_nonneg.mpr (hb j).2)
      have h1 : 0 ≤ (1-t) * ((2-r) - depth w z j) :=
        mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr (hb j).2)
      have hVj : V j = depth w z j - depth w x j -
          t * (depth w z j - (2-r)) := by
        simp [V, edgeTest]
      rw [hVj]
      refine ⟨?_, ?_, fun _ => rfl⟩
      · linarith only [h0, (hb j).1, hsmall, hcap j]
      · linarith only [h1, hr, hj]
    · have hstrict : -r < V l ∧ V l < r := by
        have hxl := (depth_in_cube hpl.2.2.1 hx w l).1
        obtain ⟨hpos, hlt, hshift, hlt'⟩ := scale _ (hb l).1 (hb l).2
        simp only [V, edgeTest, if_neg hlj]
        by_cases hli : l = i
        · rw [if_pos hli]
          constructor <;> linarith only [hcap l, hshift, hlt', hxl]
        · rw [if_neg hli]
          have hd : depth w x l ≤ r := by
            simpa using hcell.2 l hli
          constructor <;> linarith only [hpos, hlt, hd, hxl]
      exact ⟨hstrict.1, hstrict.2.le, fun he => (hstrict.2.ne he).elim⟩
  have hsum : (∑ l, r * |u l|) ≤ ∑ l, V l * u l := by
    calc
      (∑ l, r * |u l|) = r * (∑ l, |u l|) := by
        rw [Finset.mul_sum]
      _ ≤ (∑ l, (depth w z l - depth w x l) * u l) -
          t * (∑ l, edgeTest w z r i j A l * u l) := by
        linarith only [hbox, mul_nonpos_of_nonneg_of_nonpos ht.le hmiss]
      _ = ∑ l, V l * u l := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro l _
        dsimp only [V]
        ring
  have hactive := strict_test_active hV hsum
  have hoff : ∀ l, l ≠ j → u l = 0 := by
    intro l hlj
    by_contra hl
    exact hlj (hactive l hl).1
  have huj : u j ≠ 0 := by
    intro hz
    apply hne
    funext l
    by_cases hlj : l = j
    · subst l
      exact hz
    · exact hoff l hlj
  have hujpos : 0 < u j := (hactive j huj).2
  obtain ⟨y, hy, hyj⟩ := depth_at_facet hpl.2.2.2 w j
  have h := hs y hy
  rw [Finset.sum_eq_single j] at h
  · rw [hyj, sub_zero] at h
    exact not_lt_of_ge h (mul_pos (hrpos.trans_le hj) hujpos)
  · intro l _ hlj
    rw [hoff l hlj, mul_zero]
  · simp

end NearCube
