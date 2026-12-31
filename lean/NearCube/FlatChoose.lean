-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FlatData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S A T : Finset (Word m)} {r : Word m → Coords m}
  {v w u : Word m} {i j : Fin m} {x z d : Euc m} {t : ℝ} {a : Coords m}

theorem spare_directions {F : Set (Euc m)} (V : Finset (Euc m)) (X : Finset (Euc m)) :
    ∃ g : Euc m → Coords m, (∀ d i, 0 < g d i) ∧
      ∀ d ∈ V, ∀ z ∈ X, Illuminates F d z → Illuminates F (inwardAt (trialWord d) (g d)) z := by
  have hh (d : Euc m) : ∃ a : Coords m, (∀ i, 0 < a i) ∧
      ∀ z : ↥X, Illuminates F d z.val → Illuminates F (inwardAt (trialWord d) a) z.val := by
    let u := inwardAt (trialWord d) (fun _ => 1)
    have hc : Continuous (fun t : ℝ => d + t • u) := by fun_prop
    have hs (z : ↥X) : ∀ᶠ t : ℝ in 𝓝[>] 0,
        Illuminates F d z.val → Illuminates F (d + t • u) z.val := by
      by_cases hz : Illuminates F d z.val
      case neg => exact Eventually.of_forall fun _ h => (hz h).elim
      have h0 : d + (0:ℝ) • u ∈ {w | Illuminates F w z.val} := by simpa using hz
      have h : ∀ᶠ t : ℝ in 𝓝 0, Illuminates F (d + t • u) z.val :=
        ((isOpen_illuminating_dirs F z.val).preimage hc).mem_nhds h0
      exact (h.filter_mono nhdsWithin_le_nhds).mono fun t h _ => h
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,hall⟩ := (hpos.and (Filter.eventually_all.mpr hs)).exists
    have he : inwardAt (trialWord d) (fun i => |d i| + t) = d + t • u := by
      ext i
      change trialSign (trialWord d) i * (|d i| + t) =
        d i + t * (trialSign (trialWord d) i * 1)
      by_cases h : d i < 0
      · simp [trialSign,trialWord,h,abs_of_neg h]; ring
      simp [trialSign,trialWord,h,abs_of_nonneg (le_of_not_gt h)]
    exact ⟨fun i => |d i| + t,fun i => by positivity,by rw [he]; exact hall⟩
  choose g hg hg' using hh
  exact ⟨g,hg,fun d _ z hz => hg' d ⟨z,hz⟩⟩

end NearCube
