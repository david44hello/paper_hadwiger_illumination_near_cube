-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodePerfect

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m j a b s : ℕ} {w u : Word m} {i k : Fin m}
  {X I D : Type} {r t ε : ℝ}

def walkBit (w : Word m) : Option (Fin m) → Word m
  | none => w
  | some i => flipAt w i

def packColors (f : Word m → X) : Prop :=
  ∀ w, Function.Injective (f ∘ walkBit w)

def coverColors (f : Word m → X) : Prop :=
  ∀ w, Function.Surjective (f ∘ walkBit w)

def wordFiber (f : Word m → X) (x : X) := Finset.univ.filter (fun w => f w = x)

theorem pack_fiber {f : Word m → X} (hf : packColors f) (x : X) :
    separated 3 (wordFiber f x) := by
  intro u hu w hw hne
  have he := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hw).2.symm
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hh := hamming_erase hi
  by_contra! h
  have hb : w ∈ codeBall (flipAt u i) := in_code_ball.mpr (by omega)
  rw [code_ball_form,Finset.mem_insert] at hb
  rcases hb with rfl|hb
  · have he' : none = some i := @hf u none (some i) he
    contradiction
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hb
  rw [← flip_twice u i] at he
  have hk : some i = some k := @hf (flipAt u i) (some i) (some k)
    (by simpa only [Function.comp_apply,walkBit,flip_twice] using he)
  have heq := Option.some.inj hk
  subst k
  exact hne (flip_twice _ _).symm

theorem cover_fiber {f : Word m → X} (hf : coverColors f) (x : X) :
    coversWords (wordFiber f x) := by
  intro w
  obtain ⟨i,hi⟩ := hf w x
  refine ⟨walkBit w i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,?_⟩
  cases i <;> simp [walkBit,hamming_flip]

theorem word_fiber_total [Fintype X] (f : Word m → X) :
    ∑ x, (wordFiber f x).card = 2^m := by
  simp only [wordFiber,Finset.card_filter]
  rw [Finset.sum_comm]
  simp [Word]

theorem pack_color_bound [Fintype X] {f : Word m → X} (hf : packColors f) :
    2^m ≤ Fintype.card X * codeSize m := by
  rw [← word_fiber_total f]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun x _ => code_le_max (pack_fiber hf x)

theorem cover_color_bound [Fintype X] {f : Word m → X} (hf : coverColors f) :
    Fintype.card X * coverSize m ≤ 2^m := by
  rw [← word_fiber_total f]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun x _ => cover_min_le (cover_fiber hf x)

end NearCube
