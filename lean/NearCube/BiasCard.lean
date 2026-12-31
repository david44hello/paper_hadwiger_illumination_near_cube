-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EqualData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ} {H : Finset (Fin m)} {y : Euc m} {b v : Word m}
  {u : Coords m} {a : Word m → Coords m}

private lemma abs_paritySign_eq_one (w : Word m) : |paritySign w| = 1 := by
  have h (s : Finset (Fin m)) : |∏ i ∈ s, diagonal w i| = 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, abs_mul, ih, mul_one]
      rcases diagonal_entry w i with he | he <;> simp [he]
  exact h Finset.univ

private lemma bit_eq_of_scaled {b c : Bool} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (h : s * (-(if b then (1 : ℝ) else -1)) =
      t * (-(if c then (1 : ℝ) else -1))) : b = c := by
  cases b <;> cases c <;> simp at h ⊢ <;> linarith

theorem bias_card (p : Fin m) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    (Finset.univ.image (bias p ε)).card = 2^m := by
  have hpos (w : Word m) (i : Fin m) :
      0 < 1 + (if i = p then ε * paritySign w else 0) := by
    by_cases hi : i = p
    · rw [if_pos hi]
      have hbound : |ε * paritySign w| < 1 := by
        rw [abs_mul, abs_of_pos hε, abs_paritySign_eq_one, mul_one]
        exact hε'
      linarith [(abs_lt.mp hbound).1]
    · rw [if_neg hi]
      norm_num
  have hinj : Function.Injective (bias p ε) := by
    intro v w hvw
    funext i
    have heq := congrArg (fun x : Euc m => x i) hvw
    exact bit_eq_of_scaled (b := v i) (c := w i)
      (hpos v i) (hpos w i) heq
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  simp [Word, Fintype.card_fun]

end NearCube
