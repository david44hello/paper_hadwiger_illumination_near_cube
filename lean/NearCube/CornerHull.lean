-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

private lemma functional_coordinates {n : ℕ} (f : Euc n →L[ℝ] ℝ) :
    ∃ a : Fin n → ℝ, ∀ x : Euc n, f x = ∑ i, x i * a i := by
  let e : Fin n → Euc n := fun i => EuclideanSpace.single i 1
  refine ⟨fun i => f (e i), ?_⟩
  intro x
  have hsum : (∑ i, x i • e i) = x := by
    ext j
    let p : Euc n →ₗ[ℝ] ℝ :=
      { toFun := fun z => z j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change p (∑ i, x i • e i) = x j
    rw [map_sum, Finset.sum_eq_single j]
    · change x j * (Pi.single j (1 : ℝ) : Fin n → ℝ) j = x j
      simp
    · intro i _ hij
      change x i * (Pi.single i (1 : ℝ) : Fin n → ℝ) j = 0
      simp [Pi.single_apply, hij, Ne.symm hij]
    · simp
  calc
    f x = f (∑ i, x i • e i) := congrArg f hsum.symm
    _ = ∑ i, x i * f (e i) := by
      simp only [map_sum, map_smul, smul_eq_mul]

theorem box_of_corners {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {K : Set (Euc n)}
    (hK : IsCompact K) (hc : Convex ℝ K) (hne : K.Nonempty)
    (points : ∀ w : Word n, ∃ x ∈ K, ∀ i, r ≤ signedVertex w i * x i) :
    box (0 : Euc n) r ⊆ K := by
  intro x hx
  by_contra hnot
  obtain ⟨f, u, hfu, hux⟩ :=
    geometric_hahn_banach_closed_point hc hK.isClosed hnot
  obtain ⟨a, ha⟩ := functional_coordinates f
  let w : Word n := fun i => decide (0 ≤ a i)
  obtain ⟨y, hy, hyw⟩ := points w
  have hxy : f x ≤ f y := by
    rw [ha x, ha y]
    apply Finset.sum_le_sum
    intro i _
    have hxi : |x i| ≤ r := by
      have hi := hx i
      change |x i - (0 : ℝ)| ≤ r at hi
      simpa only [sub_zero] using hi
    have hyi := hyw i
    by_cases hi : 0 ≤ a i
    · have hiy : r ≤ y i := by
        simpa [signedVertex, w, hi] using hyi
      exact mul_le_mul_of_nonneg_right ((abs_le.mp hxi).2.trans hiy) hi
    · have hiy : r ≤ -(y i) := by
        simpa [signedVertex, w, hi] using hyi
      apply mul_le_mul_of_nonpos_right _ (lt_of_not_ge hi).le
      linarith only [hiy, (abs_le.mp hxi).1]
  exact (not_lt_of_ge hxy) ((hfu y hy).trans hux)

end NearCube
