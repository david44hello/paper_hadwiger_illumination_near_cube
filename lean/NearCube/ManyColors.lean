-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FrameData
public import NearCube.EdgeData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)}

private abbrev BinaryColor (t : ℕ) := Fin t → ZMod 2

private lemma binaryColor_card (t : ℕ) :
    Fintype.card (BinaryColor t) = 2^t := by
  unfold BinaryColor
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

private lemma binaryColor_double {t : ℕ} (x : BinaryColor t) :
    x + x = 0 := by
  funext i
  change x i + x i = (0 : ZMod 2)
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private lemma color_embedding {m t : ℕ} (h : 2^t * m ≤ n) :
    Nonempty ((BinaryColor t × Fin m) ↪ Fin n) := by
  have hc : Fintype.card (BinaryColor t × Fin m) ≤ n := by
    rw [Fintype.card_prod, binaryColor_card, Fintype.card_fin]
    exact h
  let u := Fintype.equivFin (BinaryColor t × Fin m)
  refine ⟨⟨fun p => ⟨(u p).val, Nat.lt_of_lt_of_le (u p).isLt hc⟩, ?_⟩⟩
  intro p q hpq
  apply u.injective
  apply Fin.ext
  exact congrArg (fun i : Fin n => i.val) hpq

private def wordColor {m t : ℕ} (e : (BinaryColor t × Fin m) ↪ Fin n)
    (w : Word n) : BinaryColor t :=
  ∑ p : BinaryColor t × Fin m, if w (e p) then p.1 else 0

private lemma wordColor_flip {m t : ℕ} (e : (BinaryColor t × Fin m) ↪ Fin n)
    (w : Word n) (p : BinaryColor t × Fin m) :
    wordColor e (flipAt w (e p)) = wordColor e w + p.1 := by
  have hone :
      (∑ q : BinaryColor t × Fin m, if q = p then p.1 else 0) = p.1 := by
    simp
  unfold wordColor
  calc
    _ = ∑ q : BinaryColor t × Fin m,
        ((if w (e q) then q.1 else 0) + (if q = p then p.1 else 0)) := by
      refine Finset.sum_congr rfl ?_
      intro q _
      by_cases hq : q = p
      · subst q
        cases hw : w (e p) <;> simp [flipAt, hw, binaryColor_double]
      · have hne : e q ≠ e p := fun h => hq (e.injective h)
        simp [flipAt, Function.update_of_ne hne, hq]
    _ = _ := by rw [Finset.sum_add_distrib, hone]

private lemma maximum_separated_family (S : Finset (Word n)) :
    ∃ B ⊆ S, separated 2 B ∧ maxSeparated 2 S ≤ B.card := by
  let T := S.powerset.filter (separated 2)
  have hT : T.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [T, separated]
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image T Finset.card hT
  obtain ⟨hsub, hsep⟩ := Finset.mem_filter.mp hB
  refine ⟨B, Finset.mem_powerset.mp hsub, hsep, ?_⟩
  change T.sup Finset.card ≤ B.card
  apply Finset.sup_le
  intro C hC
  exact hmax C hC

private lemma small_color_class {t : ℕ} (B : Finset (Word n))
    (f : Word n → BinaryColor t) :
    ∃ c : BinaryColor t, 2^t * (B.filter fun v => f v = c).card ≤ B.card := by
  let count (c : BinaryColor t) := (B.filter fun v => f v = c).card
  obtain ⟨c, _, hc⟩ := Finset.exists_min_image
    (Finset.univ : Finset (BinaryColor t)) count Finset.univ_nonempty
  refine ⟨c, ?_⟩
  change 2^t * count c ≤ B.card
  calc
    2^t * count c = ∑ _i : BinaryColor t, count c := by
      simp only [Finset.sum_const, Finset.card_univ, binaryColor_card,
        nsmul_eq_mul, Nat.cast_id]
    _ ≤ ∑ i : BinaryColor t, count i := by
      exact Finset.sum_le_sum fun i hi => hc i hi
    _ = ∑ i : BinaryColor t, ∑ v ∈ B, if f v = i then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← Finset.sum_filter]
      simp [count, Finset.sum_const]
    _ = B.card := by
      rw [Finset.sum_comm]
      simp [Finset.sum_const]

private lemma avoid_color_bound {m t : ℕ}
    (e : (BinaryColor t × Fin m) ↪ Fin n) (c : BinaryColor t)
    (A : Finset (Word n)) (hA : ∀ v ∈ A, wordColor e v ≠ c)
    (w : Word n) :
    (flipsInto w A).card + m ≤ n := by
  let a := c - wordColor e w
  let g : Fin m ↪ Fin n :=
    { toFun := fun j => e (a, j)
      inj' := by
        intro j k hjk
        have hp : (a, j) = (a, k) := e.injective hjk
        exact congrArg Prod.snd hp }
  have hd : Disjoint (flipsInto w A) (Finset.univ.map g) := by
    apply Finset.disjoint_left.mpr
    intro i hi hgi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hgi
    have hmem : flipAt w (g j) ∈ A := (Finset.mem_filter.mp hi).2
    apply hA _ hmem
    change wordColor e (flipAt w (e (a, j))) = c
    rw [wordColor_flip]
    change wordColor e w + (c - wordColor e w) = c
    rw [add_comm, sub_add_cancel]
  simpa only [Finset.card_union_of_disjoint hd, Finset.card_map,
    Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_univ (flipsInto w A ∪ Finset.univ.map g)

theorem many_colors (S : Finset (Word n)) {m t : ℕ} (h : 2^t * m ≤ n) :
    ∃ A ⊆ S, separated 2 A ∧ (2^t-1) * maxSeparated 2 S ≤ 2^t*A.card ∧
      ∀ w : Word n, (flipsInto w A).card + m ≤ n := by
  obtain ⟨e⟩ := color_embedding h
  obtain ⟨B, hBS, hsep, hmax⟩ := maximum_separated_family S
  obtain ⟨c, hc⟩ := small_color_class B (wordColor e)
  let D := B.filter fun v => wordColor e v = c
  let A := B \ D
  have hDB : D ⊆ B := Finset.filter_subset _ _
  have hAB : A ⊆ B := by
    intro v hv
    exact (Finset.mem_sdiff.mp hv).1
  have havoid : ∀ v ∈ A, wordColor e v ≠ c := by
    intro v hv heq
    obtain ⟨hvB, hvD⟩ := Finset.mem_sdiff.mp hv
    exact hvD (Finset.mem_filter.mpr ⟨hvB, heq⟩)
  have hcount : A.card + D.card = B.card := by
    change (B \ D).card + D.card = B.card
    rw [Finset.card_sdiff_of_subset hDB,
      Nat.sub_add_cancel (Finset.card_le_card hDB)]
  have hsmall : 2^t * D.card ≤ B.card := hc
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact hBS (hAB hv)
  · intro v hv w hw hne
    exact hsep v (hAB hv) w (hAB hw) hne
  · calc
      (2^t-1) * maxSeparated 2 S ≤ (2^t-1) * B.card :=
        Nat.mul_le_mul_left _ hmax
      _ ≤ 2^t * A.card := by
        have hprod : 2^t * A.card + 2^t * D.card = 2^t * B.card := by
          rw [← Nat.mul_add, hcount]
        rw [Nat.sub_mul, one_mul]
        omega
  · exact avoid_color_bound e c A havoid

end NearCube
