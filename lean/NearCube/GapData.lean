-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CenterChoice
public import NearCube.AdvanceEntry

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

/-- Constants used by the two rigidity arguments. They are constructed
from the single strict inequality at the threshold. -/
structure GapData (α : ℝ) where
  a : ℝ
  r : ℝ
  h : ℝ
  L : ℝ
  ε : ℝ
  β : ℝ
  k : ℕ
  alphaLower : 0.2 ≤ α
  alphaUpper : α ≤ 1
  pos : 0 < r
  small : r ≤ 0.005
  room : a + 10*r ≤ α
  hpos : 0 < h
  hone : h ≤ 1
  hle : h ≤ L
  window : ∀ {m N : ℕ}, 0 < N → (1:ℝ)/N ≤ h → ∀ Y : Fin m → Mesh N,
    richGrid r Y → ∃ t, fairWindow a h L t Y
  steps : 1 ≤ k * stepDrop r L
  epos : 0 < ε
  esmall : ε ≤ 0.001
  reserve : ε ≤ r^2/4/2^k
  bpos : 0 < β
  cost : β + β/signFloor h L (r/2) ≤ ε/4

structure GapReady (g : GapData α) (m : ℕ) : Prop where
  size : 100 ≤ m
  mesh : (1:ℝ)/↑(4*m:ℕ) ≤ g.r/2
  mesh' : (1:ℝ)/↑(4*m:ℕ) ≤ g.h
  correction : (200:ℝ) ≤ g.ε*m
  choose : ∀ S : Finset (Word m), ∃ P, chosenCenters g.a g.h g.L g.β S P

variable (g : GapData α)

theorem GapData.radius : g.ε ≤ g.r^2/4 :=
  g.reserve.trans (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))

theorem GapData.max_small : g.ε/4 < g.r := by
  nlinarith [g.radius,g.pos,g.small]

theorem GapData.floor_pos : 0 < signFloor g.h g.L (g.r/2) :=
  sign_floor_pos g.hpos g.L (half_pos g.pos)

theorem GapData.ready : ∀ᶠ m : ℕ in atTop, GapReady g m := by
  have h1 := g.pos
  have h2 := g.epos
  have h3 := g.hpos
  have hg (z : ℝ) : ∀ᶠ m : ℕ in atTop, z ≤ (m:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop z)
  filter_upwards [eventually_ge_atTop (100:ℕ),hg (1/g.r),hg (1/g.h),hg (200/g.ε),
    centers_exist g.hpos g.hone g.hle g.bpos g.a] with m hm hr hh he hc
  rw [div_le_iff₀ h1] at hr
  rw [div_le_iff₀ h3] at hh
  rw [div_le_iff₀ h2] at he
  have hp : 0 < ((4*m:ℕ):ℝ) := by exact_mod_cast (show 0 < 4*m by omega)
  refine ⟨hm,?_,?_,by linarith,hc⟩ <;> rw [div_le_iff₀ hp] <;> push_cast <;> linarith

end NearCube
