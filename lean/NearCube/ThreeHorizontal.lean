-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ThreeData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {d : ℕ} {K : Set (Prism d)} {B : Set (Euc d)}
  {w : Word 3} {i j : Triple} {s t : ℝ} {a : Coords 3}
  {z : Prism d} {u : Euc d} {x : Euc 3} {f : Prism d →ₗ[ℝ] ℝ}

theorem three_horizontal (h : faceHyp 1 B K) (hf : IsOutwardNormal K z f)
    (hu : z.1 + u ∈ interior B)
    (hmax : ∀ b ∈ B, ∃ y : Euc 3, (b,y) ∈ K ∧ f (z.1,z.2) ≤ f (z.1,y))
    (hne : ∃ b : Euc d, f (b,0) ≠ 0) :
    f (u,0) < 0 := by
  obtain ⟨_, _, hsup⟩ := hf
  obtain ⟨e, he⟩ := hne
  have hsplit : ∀ (b : Euc d) (y : Euc 3), f (b,y) = f (b,0) + f (0,y) := by
    intro b y
    have hp : ((b,y) : Prism d) = ((b,0) : Prism d) + ((0,y) : Prism d) := by simp
    exact (congrArg f hp).trans (map_add f _ _)
  have hadd : ∀ b c : Euc d, f (b + c,0) = f (b,0) + f (c,0) := by
    intro b c
    have hp : ((b + c,0) : Prism d) = ((b,0) : Prism d) + ((c,0) : Prism d) := by simp
    exact (congrArg f hp).trans (map_add f _ _)
  have hsm : ∀ (r : ℝ) (b : Euc d), f (r • b,0) = r * f (b,0) := by
    intro r b
    have hp : ((r • b,0) : Prism d) = r • ((b,0) : Prism d) := by simp
    exact (congrArg f hp).trans (map_smul f _ _)
  -- The horizontal part of `f` supports `B` at `z.1`.
  have hbase : ∀ b ∈ B, f (b,0) ≤ f (z.1,0) := by
    intro b hb
    obtain ⟨y, hy, hzy⟩ := hmax b hb
    have h1 : f (b,y) ≤ f (z.1,z.2) := hsup (b,y) hy
    have h2 := hsplit b y
    have h3 := hsplit z.1 y
    linarith
  -- Move the interior point slightly in a direction increasing the functional.
  have hc : Continuous (fun r : ℝ => z.1 + u + r • (f (e,0) • e)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ho : IsOpen {r : ℝ | z.1 + u + r • (f (e,0) • e) ∈ interior B} :=
    isOpen_interior.preimage hc
  have h0 : (0 : ℝ) ∈ {r : ℝ | z.1 + u + r • (f (e,0) • e) ∈ interior B} := by
    change z.1 + u + (0 : ℝ) • (f (e,0) • e) ∈ interior B
    rw [zero_smul, add_zero]
    exact hu
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hin : z.1 + u + (ε / 2) • (f (e,0) • e) ∈ interior B := hball hmem
  have hle := hbase _ (interior_subset hin)
  have e1 := hadd (z.1 + u) ((ε / 2) • (f (e,0) • e))
  have e2 := hadd z.1 u
  have e3 := hsm (ε / 2) (f (e,0) • e)
  have e4 := hsm (f (e,0)) e
  rw [e4] at e3
  have hpos : 0 < ε / 2 * (f (e,0) * f (e,0)) :=
    mul_pos (half_pos hε) (mul_self_pos.mpr he)
  linarith

end NearCube
