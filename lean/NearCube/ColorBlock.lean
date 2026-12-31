-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ProjectiveColors
public import NearCube.CodeBinary

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m j a b s : ℕ} {w u : Word m} {i k : Fin m}
  {X I D : Type} {r t ε : ℝ}

variable {R V : Type} [Field R] [AddCommGroup V] [Module R V] [Fintype (Projectivization R V)]

abbrev Ray (R V : Type) [Field R] [AddCommGroup V] [Module R V] := Projectivization R V

abbrev BlockIndex (R V : Type) [Field R] [AddCommGroup V] [Module R V] (s : ℕ) :=
  Option (Ray R V × {u : BitVector s // u ≠ 0})

def blockShift : BlockIndex R V s → (Ray R V → BitVector s)
  | none => 0
  | some (p,u) => Pi.single p u.val

def blockColor (φ : BitVector s → R) (x : Ray R V → BitVector s) :=
  ∑ p, φ (x p) • p.rep

theorem block_none (φ : BitVector s → R) (x : Ray R V → BitVector s) :
    blockColor φ (x + blockShift none) = blockColor φ x := by
  rw [blockShift,add_zero]

theorem block_some (φ : BitVector s → R) (x : Ray R V → BitVector s)
    (p : Ray R V) (u : {u : BitVector s // u ≠ 0}) :
    blockColor φ (x + blockShift (some (p,u))) - blockColor φ x =
      (φ (x p + u.val) - φ (x p)) • p.rep := by
  rw [blockColor,blockColor,← Finset.sum_sub_distrib,Finset.sum_eq_single p]
  · simp [blockShift,sub_smul]
  · intro q _ hq
    simp [blockShift,Pi.single_apply,hq]
  simp

theorem block_surjective (φ : BitVector s → R) (hf : Function.Surjective φ)
    (x : Ray R V → BitVector s) :
    Function.Surjective (fun i => blockColor φ (x + blockShift i)) := by
  intro y
  obtain ⟨i,h⟩ := ray_color_onto R V (y - blockColor φ x)
  cases i with
  | none =>
    rw [rayColor] at h
    exact ⟨none,(block_none φ x).trans (sub_eq_zero.mp h.symm).symm⟩
  | some i =>
    obtain ⟨p,c⟩ := i
    obtain ⟨b,hb⟩ := hf (c.val + φ (x p))
    have hne : b - x p ≠ 0 := by
      intro he
      rw [sub_eq_zero.mp he] at hb
      exact c.property (add_right_cancel (hb.symm.trans (zero_add _).symm))
    refine ⟨some (p,⟨b-x p,hne⟩),?_⟩
    suffices h' : blockColor φ (x + blockShift (some (p,⟨b-x p,hne⟩))) - blockColor φ x = y - blockColor φ x from (sub_left_inj.mp h')
    rw [block_some]
    simp only [add_sub_cancel,hb,add_sub_cancel_right]
    exact h

end NearCube
