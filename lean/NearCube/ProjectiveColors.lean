-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m j a b s : ℕ} {w u : Word m} {i k : Fin m}
  {X I D : Type} {r t ε : ℝ}

open scoped Projectivization

variable {R V : Type} [Field R] [AddCommGroup V] [Module R V]

def rayColor : Option ((Projectivization R V) × {a : R // a ≠ 0}) → V
  | none => 0
  | some (p,c) => c.val • p.rep

theorem ray_color_onto (R V : Type) [Field R] [AddCommGroup V] [Module R V] :
    Function.Surjective (rayColor (R := R) (V := V)) := by
  intro y
  by_cases hy : y = 0
  · exact ⟨none,hy.symm⟩
  let p := Projectivization.mk R y hy
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' R y p.rep hy p.rep_ne_zero).mp
    p.mk_rep.symm
  have hne : a ≠ 0 := by rintro rfl;rw [zero_smul] at ha;exact hy ha.symm
  exact ⟨some (p,⟨a,hne⟩),ha⟩

theorem ray_color_bijective (R V : Type) [Field R] [Fintype R] [AddCommGroup V] [Module R V]
    [Fintype V] [Fintype (Projectivization R V)] :
    Function.Bijective (rayColor (R := R) (V := V)) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨ray_color_onto R V,?_⟩
  have he := Projectivization.card' R V
  simp only [Nat.card_eq_fintype_card] at he
  rw [Fintype.card_option,Fintype.card_prod]
  simpa using he.symm

end NearCube
