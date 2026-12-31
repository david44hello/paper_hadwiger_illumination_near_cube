-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ThreeData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {d : ℕ} {K : Set (Prism d)} {B : Set (Euc d)}
  {w : Word 3} {i j : Triple} {s t : ℝ} {a : Coords 3}
  {z : Prism d} {u : Euc d} {x : Euc 3} {f : Prism d →ₗ[ℝ] ℝ}

private lemma corner_mix (w : Word 3) (x y : Euc 3) (t : ℝ) (l : Triple) :
    fromCorner w (t • x + (1-t) • y) l =
      t * fromCorner w x l + (1-t) * fromCorner w y l := by
  have e : (t • x + (1-t) • y) l = t * x l + (1-t) * y l := by
    first
      | rfl
      | simp
  unfold fromCorner
  rw [e]
  split_ifs <;> ring

private lemma corner_edge (w : Word 3) (i : Triple) (s : ℝ) (l : Triple) :
    fromCorner w (edgeAt w i s) l = if l = i then s else 0 := by
  have e : edgeAt w i s l = (if w l then (1:ℝ) else 0) +
      (if l = i then s * (-(if w l then (1:ℝ) else -1)) else 0) := by
    first
      | rfl
      | simp [edgeAt, cubeCorner, diagonal, signedVertex]
  unfold fromCorner
  rw [e]
  by_cases hl : l = i <;> cases hw : w l <;> simp [hl]

private lemma corner_vertex (w v : Word 3) (y : Euc 3) (l : Triple)
    (hy : y l = cubeCorner v l) :
    fromCorner w y l = if w l = v l then 0 else 1 := by
  have e : cubeCorner v l = if v l then (1:ℝ) else 0 := by
    first
      | rfl
      | simp [cubeCorner]
  unfold fromCorner
  rw [hy, e]
  cases w l <;> cases v l <;> simp

private lemma corner_range (w : Word 3) {y : Euc 3} (hy : y ∈ unitCube 3) (l : Triple) :
    0 ≤ fromCorner w y l ∧ fromCorner w y l ≤ 1 := by
  have h0 : 0 ≤ y l := (hy l).1
  have h1 : y l ≤ 1 := (hy l).2
  unfold fromCorner
  split_ifs
  · constructor <;> linarith
  · exact ⟨h0, h1⟩

private lemma eval_mix (a : Coords 3) (w : Word 3) (x y : Euc 3) (t : ℝ) :
    coordEval a w (t • x + (1-t) • y) =
      t * coordEval a w x + (1-t) * coordEval a w y := by
  unfold coordEval
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [corner_mix]
  ring

private lemma eval_edge (a : Coords 3) (w : Word 3) (i : Triple) (s : ℝ) :
    coordEval a w (edgeAt w i s) = s * a i := by
  unfold coordEval
  rw [Finset.sum_eq_single i]
  · rw [corner_edge, ite_eq_left rfl]
    ring
  · intro l _ hl
    rw [corner_edge, ite_eq_right hl]
    ring
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The endpoint in a free direction loses at most its weight. -/
private lemma free_loss (c r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    max c 0 - |c| ≤ c * r := by
  rcases le_total 0 c with hc | hc
  · rw [max_eq_left hc, abs_of_nonneg hc]
    have := mul_nonneg hc h0
    linarith
  · rw [max_eq_right hc, abs_of_nonpos hc]
    have := mul_nonneg (neg_nonneg.mpr hc) (sub_nonneg.mpr h1)
    linarith

private lemma contact_value {F : Set (Euc 3)} (hF : F ∈ faceFamily 3 1)
    (w : Word 3) (a : Coords 3) (j : Triple) :
    ∃ y ∈ F, (∑ l, max (a l) 0) - |a j| ≤ coordEval a w y := by
  obtain ⟨_, _, hsub, hmeet⟩ := hF
  let v : Word 3 := fun l => if 0 < a l then ! w l else w l
  obtain ⟨y, hyF, hy⟩ := hmeet {j} (Finset.card_singleton j) v
  refine ⟨y, hyF, ?_⟩
  have hterm : ∀ l : Triple,
      max (a l) 0 - (if l = j then |a j| else 0) ≤ a l * fromCorner w y l := by
    intro l
    by_cases hl : l = j
    · subst l
      rw [ite_eq_left rfl]
      obtain ⟨h0, h1⟩ := corner_range w (hsub hyF) j
      exact free_loss _ _ h0 h1
    · rw [ite_eq_right hl, corner_vertex w v y l (hy l (by simpa using hl))]
      by_cases hp : 0 < a l
      · have hv : ¬ w l = v l := by
          have hv' : v l = ! w l := ite_eq_left hp
          rw [hv']
          cases w l <;> simp
        rw [ite_eq_right hv, max_eq_left hp.le]
        linarith
      · have hv : w l = v l := by
          have hv' : v l = w l := ite_eq_right hp
          exact hv'.symm
        rw [ite_eq_left hv, max_eq_right (not_lt.mp hp)]
        linarith
  have hsum := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset Triple)) => hterm l
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j,
    ite_eq_left (Finset.mem_univ j)] at hsum
  exact hsum

theorem three_bound (h : faceHyp 1 B K) (hf : IsOutwardNormal K z f)
    (ha : ∀ x : Euc 3, ∀ b : Euc d, f (b,x) = f (b,cubeCorner w) + coordEval a w x)
    (hs : s ∈ Icc (0:ℝ) (1/2)) (ht : t ∈ Icc (0:ℝ) (1/2))
    (hx : (z.1,x) ∈ K) (hz : z.2 = t • x + (1-t) • edgeAt w i s) :
    coordEval a w z.2 ≤ s * a i ∧ edgeBound a i s := by
  obtain ⟨hzK, _, hmax⟩ := hf
  have support : ∀ y : Euc 3, (z.1,y) ∈ K → coordEval a w y ≤ coordEval a w z.2 := by
    intro y hy
    have h1 : f (z.1,y) ≤ f (z.1,z.2) := hmax _ hy
    rw [ha y z.1, ha z.2 z.1] at h1
    linarith
  have hval : coordEval a w z.2 = t * coordEval a w x + (1-t) * (s * a i) := by
    rw [hz, eval_mix, eval_edge]
  have hfirst : coordEval a w z.2 ≤ s * a i := by
    have h1 := mul_le_mul_of_nonneg_left (support x hx) ht.1
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have h2 : (1-t) * coordEval a w z.2 ≤ (1-t) * (s * a i) := by linarith
    exact le_of_mul_le_mul_left h2 ht1
  refine ⟨hfirst, fun j => ?_⟩
  have hb : z.1 ∈ B := by
    rw [← h.2.2.2.1]
    exact ⟨z, hzK, rfl⟩
  obtain ⟨y, hyF, hy⟩ := contact_value (all_slices h z.1 hb) w a j
  have h1 := support y hyF
  linarith

end NearCube
