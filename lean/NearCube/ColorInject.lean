-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ColorBlock

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m j a b s : ℕ} {w u : Word m} {i k : Fin m}
  {X I D : Type} {r t ε : ℝ}

variable {R V : Type} [Field R] [AddCommGroup V] [Module R V] [Fintype (Projectivization R V)]

theorem block_diff_ne {φ : BitVector s → R} (hf : Function.Injective φ)
    (x : BitVector s) (u : {u : BitVector s // u ≠ 0}) :
    φ (x + u.val) - φ x ≠ 0 := fun h =>
  u.property (add_left_cancel ((hf (sub_eq_zero.mp h)).trans (add_zero x).symm))

def alterBlock (φ : BitVector s → R) (hf : Function.Injective φ)
    (x : Ray R V → BitVector s) :
    BlockIndex R V s → Option (Ray R V × {r : R // r ≠ 0})
  | none => none
  | some (p,u) => some (p,⟨φ (x p + u.val) - φ (x p),block_diff_ne hf (x p) u⟩)

theorem alter_injective (φ : BitVector s → R) (hf : Function.Injective φ)
    (x : Ray R V → BitVector s) : Function.Injective (alterBlock φ hf x) := by
  rintro (_|⟨p,u⟩) (_|⟨q,v⟩) he
  · rfl
  · cases he
  · cases he
  have heq := Option.some.inj he
  have hh : p = q := congrArg Prod.fst heq
  subst q
  have hu : φ (x p + u.val) - φ (x p) = φ (x p + v.val) - φ (x p) :=
    congrArg (fun z => z.2.val) heq
  have hv : u = v := Subtype.ext (add_left_cancel (hf (sub_left_inj.mp hu)))
  rw [hv]

theorem block_injective [Fintype R] [Fintype V]
    (φ : BitVector s → R) (hf : Function.Injective φ) (x : Ray R V → BitVector s) :
    Function.Injective (fun i => blockColor φ (x + blockShift i)) := by
  have h (i : BlockIndex R V s) :
      blockColor φ (x + blockShift i) - blockColor φ x = rayColor (alterBlock φ hf x i) := by
    rcases i with _|⟨p,u⟩
    · rw [block_none,sub_self];rfl
    exact block_some φ x p u
  intro i k he
  apply alter_injective φ hf x
  apply (ray_color_bijective R V).1
  rw [← h,← h,show blockColor φ (x + blockShift i) = blockColor φ (x + blockShift k) from he]

end NearCube
