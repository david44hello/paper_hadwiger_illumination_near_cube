-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ShortSupport
public import NearCube.ChooseEntropy

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

open Real

theorem joint_binary {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (u+v) * binaryH (u/(u+v)) = jointEntropy u v := by
  have hs := (add_pos hu hv).ne'
  rw [joint_tangent hu hv,binaryH,show 1-u/(u+v) = v/(u+v) by field_simp; ring]
  field_simp
  ring

theorem joint_choose {n j l : ℕ} (hj : 0 < j) (hl : 0 < l) (hn : n = j+l) :
    let T := jointEntropy j l + (log n - log j - log l)/2
    T - log 8 ≤ log (n.choose j) ∧ log (n.choose j) ≤ T := by
  obtain ⟨h1,h2⟩ := choose_entropy hj hl hn
  have hn' : 0 < n := by omega
  have hp : 0 < n.choose j := Nat.choose_pos (by omega)
  have hb : (n:ℝ) * binaryH (j/n) = jointEntropy j l := by
    rw [hn,Nat.cast_add]
    exact joint_binary (by positivity) (by positivity)
  have ht := log_le_log (by positivity) h1
  have hu := log_le_log (by positivity) h2
  simp (disch := positivity) only [log_mul,log_sqrt,log_exp,hb] at ht hu
  dsimp only
  constructor <;> linarith

end NearCube
