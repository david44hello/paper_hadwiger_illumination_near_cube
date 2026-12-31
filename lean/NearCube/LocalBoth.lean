-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LocalLight
public import NearCube.HalfOverflow

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {w v : Word n} {i j : Fin n} {x y p : Euc n}
  {r a A h δ γ η C q β B g : ℝ}

theorem enlarged_lights (hin : thickHalf n 0.316 ⊆ K) : crossLights K := by
  intro w x hx m t ht hsmall
  have hu := interior_of_overflow_lt hin hsmall
  exact ⟨fun hz => hx.2 (by simpa [hz] using hu),t,ht,hu⟩

theorem patch_plain (hK : IsConvexBody K) (ho : K ⊆ Q n)
    (hin : box (0:Euc n) (1/2) ⊆ interior K) (v : Word n) (x : Euc n)
    (hx : x ∈ frontier K) (hv : orthant v x) : Illuminates K (diagonal v) x := by
  have hm : x + (1/2:ℝ) • diagonal v ∈ interior K := by
    apply hin
    intro i
    have hlo := hv i
    have hi := (abs_le.mp (reflected_bound v (ho (hK.frontier_subset hx)) i)).2
    change 0 ≤ signedVertex v i * x i at hlo
    change signedVertex v i * x i ≤ 1 at hi
    change |x i + (1/2:ℝ) * -signedVertex v i - 0| ≤ 1/2
    have hsign : signedVertex v i = 1 ∨ signedVertex v i = -1 := by
      change (if v i then (1:ℝ) else -1) = 1 ∨ (if v i then (1:ℝ) else -1) = -1
      cases v i <;> simp
    rcases hsign with h|h <;> rw [h] at hi hlo ⊢ <;> rw [abs_le] <;> constructor <;> linarith
  exact ⟨fun hz => hx.2 (by simpa [hz] using hm),1/2,by norm_num,hm⟩

end NearCube
