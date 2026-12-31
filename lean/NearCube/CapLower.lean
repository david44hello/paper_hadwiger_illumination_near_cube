-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

private lemma cap_coefficients {n : ℕ} (f : Euc n →L[ℝ] ℝ) :
    ∃ a : Fin n → ℝ, ∀ x : Euc n, f x = ∑ i, x i * a i := by
  let e : Fin n → Euc n := fun i => EuclideanSpace.single i (1 : ℝ)
  refine ⟨fun i => f (e i), ?_⟩
  intro x
  have hx : (∑ i, x i • e i) = x := by
    ext j
    let ev : Euc n →ₗ[ℝ] ℝ :=
      { toFun := fun v => v j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hev (i : Fin n) : ev (e i) = if j = i then 1 else 0 := by
      change (Pi.single i (1 : ℝ) : Fin n → ℝ) j = _
      simp [Pi.single_apply, eq_comm]
    change ev (∑ i, x i • e i) = x j
    simp only [map_sum, map_smul, smul_eq_mul, hev]
    simp [mul_ite]
  calc
    f x = f (∑ i, x i • e i) := congrArg f hx.symm
    _ = ∑ i, x i * f (e i) := by
      simp only [map_sum, map_smul, smul_eq_mul]

private def capWord {n : ℕ} (a : Fin n → ℝ) (A : Finset (Fin n)) : Word n :=
  fun i => if 0 ≤ a i then decide (i ∉ A) else decide (i ∈ A)

private lemma capWord_injective {n : ℕ} (a : Fin n → ℝ) :
    Function.Injective (capWord a) := by
  intro A B h
  ext i
  have hi := congrFun h i
  by_cases ha : 0 ≤ a i <;>
    by_cases hA : i ∈ A <;>
    by_cases hB : i ∈ B <;>
    simp [capWord, ha, hA, hB] at hi ⊢

private lemma capWord_value {n : ℕ} (a : Fin n → ℝ) (A : Finset (Fin n)) :
    (∑ i, signedVertex (capWord a A) i * a i) =
      (∑ i, |a i|) - 2 * (∑ i ∈ A, |a i|) := by
  have hterm (i : Fin n) :
      signedVertex (capWord a A) i * a i =
        |a i| - 2 * (if i ∈ A then |a i| else 0) := by
    change (if capWord a A i then (1 : ℝ) else -1) * a i = _
    by_cases ha : 0 ≤ a i
    · rw [abs_of_nonneg ha]
      by_cases hi : i ∈ A <;> simp [capWord, ha, hi] <;> ring
    · rw [abs_of_neg (lt_of_not_ge ha)]
      by_cases hi : i ∈ A <;> simp [capWord, ha, hi] <;> ring
  have hfilter : (Finset.univ.filter fun i => i ∈ A) = A := by
    ext i
    simp
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_filter, hfilter]

private lemma cap_box_bound {n : ℕ} {r : ℝ} {x : Euc n}
    (hx : x ∈ box (0 : Euc n) r) (a : Fin n → ℝ) :
    (∑ i, x i * a i) ≤ r * (∑ i, |a i|) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hxi : |x i| ≤ r := by
    have hi := hx i
    change |x i - (0 : ℝ)| ≤ r at hi
    simpa only [sub_zero] using hi
  calc
    x i * a i ≤ |x i * a i| := le_abs_self _
    _ = |x i| * |a i| := abs_mul _ _
    _ ≤ r * |a i| := mul_le_mul_of_nonneg_right hxi (abs_nonneg _)

private lemma cap_mass_pos {n : ℕ} {K : Set (Euc n)} (hK : K.Nonempty)
    {x : Euc n} (f : Euc n →L[ℝ] ℝ) (a : Fin n → ℝ)
    (hf : ∀ z : Euc n, f z = ∑ i, z i * a i)
    (hsep : ∀ y ∈ K, f y < f x) :
    0 < ∑ i, |a i| := by
  have hne : ∃ i, a i ≠ 0 := by
    by_contra! hz
    obtain ⟨y, hy⟩ := hK
    have hlt := hsep y hy
    rw [hf y, hf x] at hlt
    simp [hz] at hlt
  obtain ⟨i, hi⟩ := hne
  exact Finset.sum_pos' (fun j _ => abs_nonneg (a j))
    ⟨i, Finset.mem_univ i, abs_pos.mpr hi⟩

theorem missing_cap_interior {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    {K : Set (Euc n)} (hK : IsConvexBody K)
    (miss : ¬ box (0 : Euc n) (1-2*p) ⊆ interior K) :
    capCount n p ≤ (Finset.univ.filter fun w : Word n => signedVertex w ∉ K).card := by
  obtain ⟨x, hx, hxK⟩ := Set.not_subset.mp miss
  obtain ⟨f,hsep⟩ :=
    geometric_hahn_banach_open_point hK.convex.interior isOpen_interior hxK
  have hweak : K ⊆ {y | f y ≤ f x} := by
    have hs : interior K ⊆ {y | f y ≤ f x} := fun y hy => (hsep y hy).le
    simpa only [hK.closure_interior_eq] using
      (isClosed_le f.continuous continuous_const).closure_subset_iff.mpr hs
  obtain ⟨a, hf⟩ := cap_coefficients f
  let S : ℝ := ∑ i, |a i|
  have hS : 0 < S := cap_mass_pos hK.2.2 f a hf hsep
  have hbound : f x ≤ (1 - 2 * p) * S := by
    rw [hf x]
    exact cap_box_bound hx a
  let w : Fin n → ℝ := fun i => |a i| / S
  have hw (A : Finset (Fin n)) :
      (∑ i ∈ A, w i) = (∑ i ∈ A, |a i|) / S := by
    simp only [w, Finset.sum_div]
  have hwone : ∑ i, w i = 1 := by
    rw [hw]
    exact div_self hS.ne'
  let small : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun A : Finset (Fin n) => ∑ i ∈ A, w i < p
  have hcap : capCount n p ≤ small.card := by
    unfold capCount
    apply Nat.sInf_le
    exact ⟨w, fun i => div_nonneg (abs_nonneg _) hS.le, hwone, rfl⟩
  refine le_trans hcap ?_
  refine Finset.card_le_card_of_injOn (capWord a) ?_ (capWord_injective a).injOn
  intro A hA
  change A ∈ small at hA
  have hsmall : (∑ i ∈ A, w i) < p := (Finset.mem_filter.mp hA).2
  rw [hw] at hsmall
  have hsum : (∑ i ∈ A, |a i|) < p * S :=
    (div_lt_iff₀ hS).mp hsmall
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro hv
  have hlt := (show f (signedVertex (capWord a A)) ≤ f x from hweak hv).trans hbound
  rw [hf (signedVertex (capWord a A)), capWord_value] at hlt
  change S - 2 * (∑ i ∈ A, |a i|) ≤ (1 - 2 * p) * S at hlt
  linarith only [hsum, hlt]

theorem missing_cap {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    {K : Set (Euc n)} (hK : IsConvexBody K)
    (miss : ¬ box (0 : Euc n) (1-2*p) ⊆ K) :
    capCount n p ≤ (Finset.univ.filter fun w : Word n => signedVertex w ∉ K).card :=
  missing_cap_interior hn hp hp' hK (fun h => miss (h.trans interior_subset))

end NearCube
