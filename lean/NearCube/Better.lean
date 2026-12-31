-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Frames

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

private def rowMap {n : ℕ} (f : Fin n → (Euc n →ₗ[ℝ] ℝ)) :
    Euc n →ₗ[ℝ] Euc n where
  toFun x := WithLp.toLp 2 (fun i => f i x)
  map_add' x y := by
    ext i
    change f i (x + y) = f i x + f i y
    exact map_add (f i) x y
  map_smul' a x := by
    ext i
    change f i (a • x) = a • f i x
    exact map_smul (f i) a x

private lemma convex_translated_image {n : ℕ}
    (A : Euc n →ₗ[ℝ] Euc n) (b : Euc n) {K : Set (Euc n)}
    (hc : Convex ℝ K) :
    Convex ℝ ((fun x => A x + b) '' K) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ u v hu hv huv
  refine ⟨u • x + v • y, hc hx hy hu hv huv, ?_⟩
  change A (u • x + v • y) + b = u • (A x + b) + v • (A y + b)
  calc
    A (u • x + v • y) + b =
        (u • A x + v • A y) + (u • b + v • b) := by
      rw [map_add, map_smul, map_smul, ← add_smul, huv, one_smul]
    _ = u • (A x + b) + v • (A y + b) := by
      rw [smul_add, smul_add]
      abel

private lemma surjective_of_inner_box {n : ℕ} (hn : 1 ≤ n)
    (A : Euc n →ₗ[ℝ] Euc n) (b : Euc n) {K : Set (Euc n)}
    {s : ℝ} (hs : 0 < s)
    (hin : box (0 : Euc n) s ⊆ (fun x => A x + b) '' K) :
    Function.Surjective A := by
  have hz : (0 : Euc n) ∈ box (0 : Euc n) s := by
    intro i
    rw [sub_self, abs_zero]
    exact hs.le
  obtain ⟨x₀, _, hx₀⟩ := hin hz
  change A x₀ + b = 0 at hx₀
  intro y
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin n => |y i|) hne
  let t : ℝ := s / (|y j| + 1)
  have hd : 0 < |y j| + 1 := by positivity
  have ht : 0 < t := div_pos hs hd
  have hy : t • y ∈ box (0 : Euc n) s := by
    intro i
    change |t * y i - 0| ≤ s
    rw [sub_zero, abs_mul, abs_of_pos ht]
    calc
      t * |y i| ≤ t * (|y j| + 1) := by
        apply mul_le_mul_of_nonneg_left _ ht.le
        exact (hj i (Finset.mem_univ i)).trans
          (le_add_of_nonneg_right zero_le_one)
      _ = s := div_mul_cancel₀ _ hd.ne'
  obtain ⟨x, _, hx⟩ := hin hy
  change A x + b = t • y at hx
  have hdiff : A (x - x₀) = t • y := by
    rw [map_sub, ← hx, sub_eq_iff_eq_add, add_assoc,
      add_comm b (A x₀), hx₀, add_zero]
  refine ⟨t⁻¹ • (x - x₀), ?_⟩
  rw [map_smul, hdiff, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

theorem better_factor {n : ℕ} (hn : 1 ≤ n) {K : Set (Euc n)}
    (hK : IsConvexBody K) {r : ℝ} (hr : 0 < r) (rows : betterRows K r) :
    ∃ (G : Euc n ≃ᵃ[ℝ] Euc n) (s : ℝ), r < s ∧ s ≤ 1 ∧
       box (0 : Euc n) s ⊆ G '' K ∧ G '' K ⊆ Q n := by
  obtain ⟨p, hp, hrows⟩ := rows
  choose f b hf using hrows
  let A : Euc n →ₗ[ℝ] Euc n := rowMap f
  let c : Euc n := WithLp.toLp 2 b
  let g : Euc n → Euc n := fun x => A x + c
  have hg : Continuous g := by
    exact A.continuous_of_finiteDimensional.add continuous_const
  have houter : g '' K ⊆ Q n := by
    rintro _ ⟨x, hx, rfl⟩ i
    change |f i x + b i - 0| ≤ 1
    rw [sub_zero]
    exact (hf i).1 x hx
  let d : Word n × Fin n → ℝ :=
    fun q => signedVertex q.1 q.2 * (g (p q.1)) q.2
  let w₀ : Word n := fun _ => true
  let i₀ : Fin n := ⟨0, hn⟩
  have hne : (Finset.univ : Finset (Word n × Fin n)).Nonempty :=
    ⟨(w₀, i₀), Finset.mem_univ _⟩
  obtain ⟨q, _, hq⟩ := Finset.exists_min_image Finset.univ d hne
  have hrs : r < d q := by
    exact (hf q.2).2 q.1
  have hs1 : d q ≤ 1 := by
    refine (hq (w₀, i₀) (Finset.mem_univ _)).trans ?_
    change (1 : ℝ) * (f i₀ (p w₀) + b i₀) ≤ 1
    rw [one_mul]
    exact (le_abs_self _).trans ((hf i₀).1 (p w₀) (hp w₀))
  have hs : 0 < d q := hr.trans hrs
  have hin : box (0 : Euc n) (d q) ⊆ g '' K := by
    refine box_of_corners hs.le (hK.isCompact.image hg)
      (convex_translated_image A c hK.convex) (hK.nonempty.image g) ?_
    intro w
    refine ⟨g (p w), ⟨p w, hp w, rfl⟩, ?_⟩
    intro i
    exact hq (w, i) (Finset.mem_univ _)
  have hsurj : Function.Surjective A :=
    surjective_of_inner_box hn A c (K := K) hs hin
  have hinj : Function.Injective A := by
    rw [LinearMap.injective_iff_surjective]
    exact hsurj
  let e : Euc n ≃ₗ[ℝ] Euc n :=
    LinearEquiv.ofBijective A ⟨hinj, hsurj⟩
  let G : Euc n ≃ᵃ[ℝ] Euc n :=
    e.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ c)
  exact ⟨G, d q, hrs, hs1, hin, houter⟩

end NearCube
