-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LocalLight
public import NearCube.TrapMass
public import NearCube.TrapCross

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {w v : Word n} {i j : Fin n} {x y p : Euc n}
  {r a A h δ γ η C q β B g : ℝ}

theorem balance_factor (hm : modelParams r a A h δ γ η C q β)
    (ho : K ⊆ Q n) {X : Set (Euc n)} (hs : X ⊆ K)
    {pts : Word n → Euc n} (ht : trapped X pts i w η q)
    (hb : a = 0 → box (0:Euc n) r ⊆ K) (hc : a ≠ 0 → thickHalf n 0.316 ⊆ K)
    (b : Balance K X i) : offNorm i b.row ≤ q := by
  have hw := (balance_row b).2.1
  have h0 : 0 ≤ b.mass := by unfold Balance.mass offNorm; positivity
  rcases hm with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have hu := trap_mass b ho hs ht (by norm_num)
    have hl := balance_lower b (by positivity) (hb rfl)
    have h' := mul_le_mul_of_nonneg_right root_interval.1.le
      (show 0 ≤ 2 + b.mass by linarith)
    linarith only [hw,hu,hl,h']
  · have hu := trap_mass b ho hs ht (by norm_num)
    have hl := trap_cross b (hc (by norm_num))
    linarith only [hw,hu,hl]

end NearCube
