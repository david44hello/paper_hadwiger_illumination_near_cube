-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ColorShift
public import NearCube.ColorInject

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m j a b s : ℕ} {w u : Word m} {i k : Fin m}
  {X I D : Type} {r t ε : ℝ}

variable {R V : Type} [Field R] [AddCommGroup V] [Module R V]
  [Fintype (Projectivization R V)] [Fintype R] [Fintype V]

abbrev ColorDomain (R V : Type) [Field R] [AddCommGroup V] [Module R V] (a s : ℕ) :=
  BitVector a × (Ray R V → BitVector s)

abbrev ColorIndex (R V : Type) [Field R] [AddCommGroup V] [Module R V] (a s : ℕ) :=
  BitVector a × BlockIndex R V s

def productShift (i : ColorIndex R V a s) : ColorDomain R V a s :=
  (i.1,blockShift i.2)

def productColor (φ : BitVector s → R) (x : ColorDomain R V a s) : BitVector a × V :=
  (x.1,blockColor φ x.2)

theorem product_double (x : ColorDomain R V a s) : x + x = 0 :=
  Prod.ext (bit_double x.1) (funext fun p => bit_double (x.2 p))

theorem pack_product (φ : BitVector s → R) (hf : Function.Injective φ)
    (hm : m+1 ≤ Fintype.card (ColorIndex R V a s)) :
    2^m ≤ Fintype.card (BitVector a × V) * codeSize m := by
  apply pack_shift (d := productShift (R := R) (V := V) (a := a) (s := s))
    (f := productColor φ) product_double hm
  intro x i k he
  apply Prod.ext
  · exact add_left_cancel (show x.1 + i.1 = x.1 + k.1 from congrArg Prod.fst he)
  exact block_injective φ hf x.2 (congrArg Prod.snd he)

theorem cover_product (φ : BitVector s → R) (hf : Function.Surjective φ)
    (hm : Fintype.card (ColorIndex R V a s) ≤ m+1) :
    Fintype.card (BitVector a × V) * coverSize m ≤ 2^m := by
  apply cover_shift (d := productShift (R := R) (V := V) (a := a) (s := s))
    (f := productColor φ) product_double hm
  rintro x ⟨y,z⟩
  obtain ⟨i,hi⟩ := block_surjective φ hf x.2 z
  exact ⟨(y-x.1,i),Prod.ext (add_sub_cancel _ _) hi⟩

end NearCube
