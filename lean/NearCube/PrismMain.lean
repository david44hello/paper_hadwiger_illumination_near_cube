-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PrismStrict
public import NearCube.PrismCube

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n k : ℕ} {B G : Set (Euc n)} {K : Set (Euc n × Euc m)}
  {p u : Euc n} {z : Euc m} {D : Finset (Word m)} {A : Finset (Word n × Word m)}
  {Z : Set (Euc m)} {d : Word m → Euc m}

/-- Theorem 17.6(c). The four alternatives in rigidityRange are the printed
ranges. The special three-dimensional case follows from closed_prism. -/
theorem prism_rigidity (hn : 1 ≤ n) (hk : 1 ≤ k) (hr : rigidityRange m k)
    (hB : IsParallelotope B) (h : faceHyp k B K) :
    illuminationNumber K ≤ 2^(n+m) ∧
    (illuminationNumber K = 2^(n+m) ↔ K = B ×ˢ unitCube m) ∧
    (illuminationNumber K = 2^(n+m) ↔
      ∃ f : Euc (n+m) ≃ᵃ[ℝ] Euc n × Euc m, f '' unitCube (n+m) = K) := by
  obtain ⟨e,rfl⟩ := hB
  have hfull (f : Euc (n+m) ≃ᵃ[ℝ] Euc n × Euc m)
      (he : f '' unitCube (n+m) = K) : illuminationNumber K = 2^(n+m) := by
    rw [← he,illuminationNumber_affine_image,unitCube_illuminationNumber (by omega)]
  by_cases he : K = (e '' unitCube n) ×ˢ unitCube m
  · obtain ⟨f,hf⟩ := prism_cube e m
    have heq := hf.trans he.symm
    have hh := hfull f heq
    exact ⟨hh.le,iff_of_true hh he,iff_of_true hh ⟨f,heq⟩⟩
  have hs := prism_strict hn hk hr e h he
  exact ⟨hs.le,iff_of_false hs.ne he,iff_of_false hs.ne fun ⟨f,hf⟩ => hs.ne (hfull f hf)⟩

theorem rigidity_asymptotic {ρ r₀ : ℝ} (hρ : ρ ∈ Set.Ioo (5/2) (13/5))
    (hz : shortThreshold ρ = 0) (hr : ρ < r₀) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ m : ℕ, r₀ * (k:ℝ) ≤ m → 1 ≤ k ∧ rigidityRange m k := by
  obtain ⟨N,hN,h⟩ := shortening_window hρ hz hr
  refine ⟨N,?_⟩
  intro k hk m hm
  refine ⟨hN.trans hk,?_⟩
  rcases le_or_gt m (3*k) with hi|hi
  · exact Or.inr (Or.inr (Or.inr (h k hk m hm hi)))
  rcases (hN.trans hk).eq_or_lt with he|he
  · exact Or.inl ⟨he.symm,by omega⟩
  exact Or.inr (Or.inl ⟨he,hi⟩)

end NearCube
