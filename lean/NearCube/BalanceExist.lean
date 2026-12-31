-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.Balance

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private def finiteCombinations (S : Set (Coords n)) : Set (Coords n) :=
  {b | ∃ (m : ℕ) (u : Fin m → ℝ) (a : Fin m → Coords n),
    (∀ j, 0 ≤ u j) ∧ (∑ j, u j) = 1 ∧ (∀ j, a j ∈ S) ∧
    ∀ l, (∑ j, u j * a j l) = b l}

private lemma combination_of_fintype {ι : Type} [Fintype ι]
    {S : Set (Coords n)} {b : Coords n}
    (u : ι → ℝ) (a : ι → Coords n)
    (hu : ∀ j, 0 ≤ u j) (hu1 : (∑ j, u j) = 1)
    (ha : ∀ j, a j ∈ S)
    (hb : ∀ l, (∑ j, u j * a j l) = b l) :
    b ∈ finiteCombinations S := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun j => u (e j), fun j => a (e j),
    fun j => hu (e j), ?_, fun j => ha (e j), ?_⟩
  · exact (e.sum_comp u).trans hu1
  · intro l
    exact (e.sum_comp (fun j => u j * a j l)).trans (hb l)

private lemma hull_subset_combinations (S : Set (Coords n)) :
    convexHull ℝ S ⊆ finiteCombinations S := by
  apply convexHull_min
  · intro a ha
    refine ⟨1, fun _ => 1, fun _ => a, fun _ => zero_le_one, ?_,
      fun _ => ha, ?_⟩
    · simp
    · intro l
      simp
  · intro b hb c hc s t hs ht hst
    obtain ⟨m, u, a, hu, hu1, ha, hba⟩ := hb
    obtain ⟨k, q, d, hq, hq1, hd, hcd⟩ := hc
    refine combination_of_fintype
      (Sum.elim (fun j => s * u j) (fun j => t * q j))
      (Sum.elim a d) ?_ ?_ ?_ ?_
    · rintro (j | j)
      · exact mul_nonneg hs (hu j)
      · exact mul_nonneg ht (hq j)
    · rw [Fintype.sum_sum_type]
      change (∑ j, s * u j) + (∑ j, t * q j) = 1
      rw [← Finset.mul_sum, ← Finset.mul_sum, hu1, hq1, mul_one, mul_one, hst]
    · rintro (j | j)
      · exact ha j
      · exact hd j
    · intro l
      rw [Fintype.sum_sum_type]
      change (∑ j, (s * u j) * a j l) + (∑ j, (t * q j) * d j l) =
        s * b l + t * c l
      simp only [mul_assoc, ← Finset.mul_sum, hba, hcd]

private lemma form_scale (c : ℝ) (a : Coords n) (x : Euc n) :
    form (c • a) x = c * form a x := by
  rw [form_apply, form_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => mul_assoc c (a l) (x l)

private lemma sum_form_of_zero {m : ℕ} (b : Fin m → Coords n)
    (hb : ∀ l, (∑ j, b j l) = 0) (v : Euc n) :
    (∑ j, form (b j) v) = 0 := by
  simp only [form_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l _
  rw [← Finset.sum_mul, hb l, zero_mul]

private lemma opposite_mass {m : ℕ} (t : Fin m → ℝ)
    (ht : (∑ j, t j) = 0) :
    (∑ j, max (-t j) 0) = ∑ j, max (t j) 0 := by
  symm
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  refine Eq.trans ?_ ht
  apply Finset.sum_congr rfl
  intro j _
  rcases le_total 0 (t j) with hj | hj
  · rw [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj), sub_zero]
  · rw [max_eq_right hj, max_eq_left (neg_nonneg.mpr hj), zero_sub, neg_neg]

private lemma le_positive_mass {m : ℕ} (t : Fin m → ℝ) (j : Fin m) :
    t j ≤ ∑ k, max (t k) 0 := by
  exact (le_max_left (t j) 0).trans
    (Finset.single_le_sum (f := fun k => max (t k) 0)
      (fun k _ => le_max_right _ _) (Finset.mem_univ j))

private lemma weighted_mass_pos {X : Set (Euc n)} {v : Euc n}
    (hp : ∀ a ∈ normals K X, a i = 0 → 0 < form a v)
    {m : ℕ} (u : Fin m → ℝ) (a : Fin m → Coords n)
    (hu : ∀ j, 0 ≤ u j) (hu1 : (∑ j, u j) = 1)
    (ha : ∀ j, a j ∈ normals K X)
    (hz : ∀ l, (∑ j, u j * a j l) = 0) :
    0 < ∑ j, max (u j * a j i) 0 := by
  by_contra hn
  have hle : (∑ j, max (u j * a j i) 0) ≤ 0 := le_of_not_gt hn
  have hnle : (∑ j, max (-(u j * a j i)) 0) ≤ 0 :=
    (opposite_mass (fun j => u j * a j i) (hz i)).le.trans hle
  have hall (j : Fin m) : u j * a j i = 0 := by
    apply le_antisymm
    · exact (le_positive_mass (fun k => u k * a k i) j).trans hle
    · exact neg_nonpos.mp
        ((le_positive_mass (fun k => -(u k * a k i)) j).trans hnle)
  have hstrict (j : Fin m) (hj : 0 < u j) :
      0 < form (u j • a j) v := by
    have hji : a j i = 0 := (mul_eq_zero.mp (hall j)).resolve_left hj.ne'
    rw [form_scale]
    exact mul_pos hj (hp (a j) (ha j) hji)
  have hnonneg (j : Fin m) : 0 ≤ form (u j • a j) v := by
    by_cases hj : u j = 0
    · simp [hj, form_zero]
    · exact (hstrict j (lt_of_le_of_ne (hu j) (Ne.symm hj))).le
  obtain ⟨j, hj⟩ : ∃ j, 0 < u j := by
    by_contra! hno
    have hsum : (∑ j, u j) ≤ 0 := Finset.sum_nonpos fun j _ => hno j
    rw [hu1] at hsum
    exact (not_le_of_gt zero_lt_one) hsum
  have hgt : 0 < ∑ k, form (u k • a k) v :=
    Finset.sum_pos' (fun k _ => hnonneg k)
      ⟨j, Finset.mem_univ j, hstrict j hj⟩
  exact hgt.ne' (sum_form_of_zero (fun k => u k • a k) hz v)

private lemma rescaled_mass {m : ℕ} (t : Fin m → ℝ) {P : ℝ}
    (ht : (∑ j, max (t j) 0) = P) (hP : 0 < P) :
    (∑ j, max (P⁻¹ * t j) 0) = 1 := by
  have hpinv : 0 ≤ P⁻¹ := (inv_pos.mpr hP).le
  calc
    (∑ j, max (P⁻¹ * t j) 0) = ∑ j, P⁻¹ * max (t j) 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rcases le_total 0 (t j) with hj | hj
      · rw [max_eq_left (mul_nonneg hpinv hj), max_eq_left hj]
      · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hpinv hj),
          max_eq_right hj, mul_zero]
    _ = 1 := by
      rw [← Finset.mul_sum, ht, inv_mul_cancel₀ hP.ne']

theorem balance_exists {X : Set (Euc n)} (h : (0 : Coords n) ∈ convexHull ℝ (normals K X))
    {v : Euc n} (hp : ∀ a ∈ normals K X, a i = 0 → 0 < form a v) :
    Nonempty (Balance K X i) := by
  obtain ⟨m, u, a, hu, hu1, ha, hz⟩ :=
    hull_subset_combinations (normals K X) h
  have hz' : ∀ l, (∑ j, u j * a j l) = 0 := fun l => hz l
  have hpoints : ∀ j, ∃ p ∈ X, ∀ y ∈ K, form (a j) y ≤ form (a j) p :=
    fun j => (ha j).2
  choose pts hmem hsupp using hpoints
  let b : Fin m → Coords n := fun j => u j • a j
  have hb : ∀ l, (∑ j, b j l) = 0 := hz'
  let P : ℝ := ∑ j, max (b j i) 0
  have hP : 0 < P := weighted_mass_pos hp u a hu hu1 ha hz'
  let c : Fin m → Coords n := fun j => P⁻¹ • b j
  have hc : ∀ l, (∑ j, c j l) = 0 := by
    intro l
    change (∑ j, P⁻¹ * b j l) = 0
    rw [← Finset.mul_sum, hb l, mul_zero]
  have hpositive : (∑ j, max (c j i) 0) = 1 :=
    rescaled_mass (fun j => b j i) rfl hP
  have hnegative : (∑ j, max (-c j i) 0) = 1 :=
    (opposite_mass (fun j => c j i) (hc i)).trans hpositive
  refine ⟨⟨m, pts, c, hmem, ?_, hc, hpositive, hnegative⟩⟩
  intro j y hy
  simp only [c, b, form_scale]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hsupp j y hy) (hu j)) (inv_pos.mpr hP).le

end NearCube
