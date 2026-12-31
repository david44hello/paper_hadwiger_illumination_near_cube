-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ColorBall

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m j a b s : ℕ} {w u : Word m} {i k : Fin m}
  {X I D : Type} {r t ε : ℝ}

variable [AddCommGroup D]

def labelSum (d : Option (Fin m) → D) (w : Word m) :=
  ∑ i, if w i then d (some i) - d none else 0

theorem label_shift (hd : ∀ x : D, x+x = 0) (d : Option (Fin m) → D)
    (w : Word m) (i : Option (Fin m)) :
    labelSum d (walkBit w i) = labelSum d w - d none + d i := by
  cases i with
  | none => simp [walkBit]
  | some i =>
    have he (k : Fin m) : (if flipAt w i k then d (some k) - d none else 0) =
        (if w k then d (some k) - d none else 0) +
        (if k = i then d (some i) - d none else 0) := by
      by_cases hk : k = i
      · subst k;cases hi : w i <;> simp [flipAt,hi,hd]
      simp [flipAt,hk]
    rw [walkBit,labelSum,labelSum,Finset.sum_congr rfl (fun k _ => he k),
      Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ i)]
    abel

variable [Fintype I] [Fintype X] {d : I → D} {f : D → X}

theorem pack_shift (hd : ∀ x : D, x+x = 0) (h : m+1 ≤ Fintype.card I)
    (hf : ∀ x, Function.Injective (fun i => f (x + d i))) :
    2^m ≤ Fintype.card X * codeSize m := by
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Option (Fin m)) ≤ Fintype.card I by simpa using h)
  apply pack_color_bound (f := f ∘ labelSum (d ∘ l))
  intro w i j he
  simp only [Function.comp_apply,label_shift hd] at he
  exact l.injective (hf (labelSum (d ∘ l) w - d (l none)) he)

theorem cover_shift [Nonempty I] (hd : ∀ x : D, x+x = 0) (h : Fintype.card I ≤ m+1)
    (hf : ∀ x, Function.Surjective (fun i => f (x + d i))) :
    Fintype.card X * coverSize m ≤ 2^m := by
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Option (Fin m)) by simpa using h)
  let u := Function.invFun l
  have hu : Function.Surjective u := Function.invFun_surjective l.injective
  apply cover_color_bound (f := f ∘ labelSum (d ∘ u))
  intro w y
  obtain ⟨i,he⟩ := hf (labelSum (d ∘ u) w - d (u none)) y
  obtain ⟨j,rfl⟩ := hu i
  exact ⟨j,by simp only [Function.comp_apply,label_shift hd]; exact he⟩

end NearCube
