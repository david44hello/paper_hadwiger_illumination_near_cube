-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ColorProduct

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m j a b s : ℕ} {w u : Word m} {i k : Fin m}
  {X I D : Type} {r t ε : ℝ}

/-- The ratio between the number of available nonzero block shifts and
the number of nonzero scalars in the projective construction. -/
def blockRatio (s b : ℕ) : ℝ := ((2:ℝ)^s - 1) / ((3:ℝ)^b - 1)

def colorCount (a b j : ℕ) : ℝ := (2:ℝ)^a * ((3:ℝ)^b)^j

theorem count_shifts (R : Type) [Field R] [Fintype R]
    (hR : Fintype.card R = 3^b) (hb : 0 < b) (a j s : ℕ)
    [Fintype (Projectivization R (Fin j → R))] :
    (Fintype.card (ColorIndex R (Fin j → R) a s) : ℝ) =
      blockRatio s b * colorCount a b j + (2:ℝ)^a * (1 - blockRatio s b) := by
  have hv := Projectivization.card' R (Fin j → R)
  simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,hR] at hv
  have h3 : 1 < (3:ℕ)^b := one_lt_pow₀ (by decide) hb.ne'
  have h2 : 1 ≤ (2:ℕ)^s := Nat.one_le_two_pow
  have he : ((3:ℝ)^b)^j = (Fintype.card (Projectivization R (Fin j → R)):ℝ) *
      ((3:ℝ)^b - 1) + 1 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub h3.le,Nat.cast_one,
      Nat.cast_ofNat] using congrArg Nat.cast (α := ℕ) (β := ℝ) hv
  have hp : 1 < (3:ℝ)^b := by exact_mod_cast h3
  rw [Fintype.card_prod,bit_card,Fintype.card_option,Fintype.card_prod,bit_label_card,
    colorCount,he,blockRatio]
  simp only [Ray,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,
    Nat.cast_sub h2]
  field_simp
  ring

end NearCube
