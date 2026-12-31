-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SavingLocal
public import NearCube.SavingAffine
public import NearCube.SavingReserved
public import NearCube.ShortMain

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n k : ℕ} {B G : Set (Euc n)} {K : Set (Euc n × Euc m)}
  {p u : Euc n} {z : Euc m} {D : Finset (Word m)} {A : Finset (Word n × Word m)}
  {Z : Set (Euc m)} {d : Word m → Euc m}

theorem savings_of_lists (hk : 1 ≤ k) (hm : 2*k < m) {P : Finset (Word m) → Prop}
    (hi : ∀ D, P D → separated 2 D) (hs : ∀ D, P D → saves k D) :
    savingsBounds m k P := by
  refine ⟨fun _ _ _ h _ hg hc _ hl D hD ha => saving_local hk hm h hg hc hl (hs D hD) ha,?_⟩
  intro n e K h A ha hh hp
  exact saving_global hk hm e h ha ⟨fun b => hi _ (hp b),hh⟩ (fun b => hs _ (hp b))

/-- Theorem 17.6(a), with the distance-three case via few_of_three. -/
theorem saving_above (hk : 1 ≤ k) (hm : 3*k < m) : savingsBounds m k (fewNeighbors k) :=
  savings_of_lists hk (by omega) (fun _ h => h.1) (fun _ => saves_above hk hm)

/-- Theorem 17.6(b), the finite sufficient condition. -/
theorem saving_finite {s : ℕ} (hk : 1 ≤ k) (hc : shorteningCondition m k s) :
    savingsBounds m k (separated 5) :=
  savings_of_lists hk (by have := hc.1; omega)
    (fun _ h v hv w hw hn => le_trans (by decide : 2 ≤ 5) (h v hv w hw hn))
    (fun _ => saves_finite hk hc)

/-- Theorem 17.6(b), the full asymptotic range. -/
theorem saving_asymptotic {ρ r₀ : ℝ} (hρ : ρ ∈ Set.Ioo (5/2) (13/5))
    (hz : shortThreshold ρ = 0) (hr : ρ < r₀) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ m : ℕ, r₀ * (k:ℝ) ≤ m → savingsBounds m k (separated 5) := by
  obtain ⟨N,hN,h⟩ := shortening_window hρ hz hr
  refine ⟨N,?_⟩
  intro k hk m hm
  rcases le_or_gt m (3*k) with hi|hi
  · obtain ⟨s,hs⟩ := h k hk m hm hi
    exact saving_finite (hN.trans hk) hs
  exact savings_of_lists (hN.trans hk) (by omega)
    (fun _ h v hv w hw hn => le_trans (by decide : 2 ≤ 5) (h v hv w hw hn))
    fun _ h => saves_above (hN.trans hk) hi (few_of_three hi fun v hv w hw hn =>
      le_trans (by decide : 3 ≤ 5) (h v hv w hw hn))

end NearCube
