-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MainNear
public import NearCube.RateMain
public import NearCube.GapRobust
public import NearCube.GapDistance
public import NearCube.FaceBound
public import NearCube.ThreeK
public import NearCube.ShortMain
public import NearCube.PrismMain
public import NearCube.SavingBounds

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

/-- Theorem 1.1 in affine coordinates, including attainment at the endpoint. -/
theorem distance_criterion {n : ℕ} {K : Set (Euc n)} (hn : 1 ≤ n) (hK : IsConvexBody K) :
    ((∃ (G : Euc n ≃ᵃ[ℝ] Euc n) (z : Euc n),
      box z (2/3) ⊆ G '' K ∧ G '' K ⊆ Q n) ↔ cubeDistance K ≤ 3/2) ∧
    (cubeDistance K ≤ 3/2 → hadwiger K) := by
  exact ⟨sandwich_iff_distance hK, distance_theorem hn hK⟩

/-- Theorem 12.1(a) with the extrema and the location of the threshold. -/
theorem universal_growth {a : ℝ} (ha : 0 < a) :
    ((0.20 : ℝ) < alphaStar ∧ alphaStar < (1/4 : ℝ)) ∧
    (∃ t : ℝ, 0 ≤ t ∧ Real.exp (-t*a) / tiltZ t = rate a) ∧
    (∀ m : ℕ, 0 < m → ∃ D : Finset (Euc m), D.card = universalCount m a ∧ truncLists m a D) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      c * rate a ^m / m ≤ universalCount m a ∧
      (universalCount m a : ℝ) ≤ C * (m:ℝ)^3 * Real.log m * rate a ^m) ∧
    Tendsto (fun m : ℕ => (universalCount m a : ℝ)^((m:ℝ)⁻¹)) atTop (𝓝 (rate a)) ∧
    (rate a = 2 ↔ alphaStar ≤ a) := by
  exact ⟨alpha_star_bounds, (rate_max ha).1, fun _ hm => universal_minimum hm ha, universal_rate ha⟩

/-- Theorem 12.3 with the metric interpretation of a distant vertex. -/
theorem robust_distance {α : ℝ} (ha : alphaStar < α) (hu : α < 1) :
    (∀ (m : ℕ) (F : Set (Euc m)) (w : Word m) (T : ℝ), 0 < T → F.Nonempty →
      (w ∈ farWords F T ↔ T ≤ cornerDistance F w)) ∧
    ∃ δ T : ℝ, 0 < δ ∧ δ < T ∧ T < 1 ∧
      ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, ∀ e : Euc n ≃ᵃ[ℝ] Euc n,
      ∀ K : Set (Euc n × Euc m), IsConvexBody K →
      (e '' unitCube n) ×ˢ scaledCore m α δ ⊆ K → K ⊆ (e '' unitCube n) ×ˢ Q m →
      illuminationNumber K + ((farBases e K T).card+1)/2 ≤ 2^(n+m) ∧
      illuminationNumber K ≤ 2^(n+m) ∧
      (illuminationNumber K = 2^(n+m) ↔ productParallelotope K) := by
  exact ⟨fun _ _ _ _ ht hf => far_distance ht hf, robust_gap ha hu⟩

/-- Theorem 17.1 above three times the face dimension. -/
theorem diagonal_list {m k : ℕ} (hk : 1 ≤ k) (hm : 3*k < m) :
    (diagonals m).card = 2^m ∧ universal (faceFamily m k) (diagonals m) := by
  exact ⟨diagonal_card m, diagonal_universal hk hm⟩

/-- Theorem 17.1 at the endpoint for k at least two. -/
theorem parity_list {m k : ℕ} (hk : 2 ≤ k) (hm : m = 3*k) (p : Fin m) :
    (∀ v : Word m, paritySign v = (-1:ℝ) ^ (Finset.univ.filter fun j => v j = true).card) ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0, universal (faceFamily m k) (Finset.univ.image (bias p ε)) ∧
      (Finset.univ.image (bias p ε)).card = 2^m := by
  exact ⟨parity_formula, three_k_parity hk hm p⟩

/-- Theorem 17.3(b), with a unique root in the indicated interval. -/
theorem below_threshold :
    ∃ ρ : ℝ, (ρ ∈ Set.Ioo (5/2) (13/5) ∧ shortThreshold ρ = 0) ∧
      (∀ t ∈ Set.Ioo (5/2) (13/5), shortThreshold t = 0 → t = ρ) ∧
      ∀ r₀ : ℝ, ρ < r₀ → ∃ N : ℕ, ∀ k ≥ N, ∀ m : ℕ, r₀ * (k:ℝ) ≤ m → belowConclusion m k := by
  obtain ⟨ρ,⟨hρ,hz⟩,huniq⟩ := threshold_root
  exact ⟨ρ,⟨hρ,hz⟩,fun _ ht he => huniq _ ⟨ht,he⟩,fun _ hr => below_asymptotic hρ hz hr⟩

/-- Theorem 17.6(b,c). For each fixed ratio above the root, both conclusions
apply in all sufficiently large face dimensions. -/
theorem saving_threshold :
    ∃ ρ : ℝ, (ρ ∈ Set.Ioo (5/2) (13/5) ∧ shortThreshold ρ = 0) ∧
      ∀ r₀ : ℝ, ρ < r₀ → ∃ N : ℕ, ∀ k ≥ N, ∀ m : ℕ, r₀ * (k:ℝ) ≤ m →
        savingsBounds m k (separated 5) ∧ 1 ≤ k ∧ rigidityRange m k := by
  obtain ⟨ρ,⟨hρ,hz⟩,_⟩ := threshold_root
  refine ⟨ρ,⟨hρ,hz⟩,?_⟩
  intro r₀ hr
  obtain ⟨N,hN⟩ := saving_asymptotic hρ hz hr
  obtain ⟨M,hM⟩ := rigidity_asymptotic hρ hz hr
  exact ⟨max N M,fun k hk m hm =>
    ⟨hN k ((le_max_left _ _).trans hk) m hm,hM k ((le_max_right _ _).trans hk) m hm⟩⟩

end NearCube
