-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private def trueBits (v : Word n) : Finset (Fin n) :=
  Finset.univ.filter fun j => v j = true

private lemma hamming_one_iff (v w : Word n) :
    hammingDist v w = 1 ↔ ∃ i : Fin n, ∀ j : Fin n, v j ≠ w j ↔ j = i := by
  unfold hammingDist
  rw [Finset.card_eq_one]
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]

private lemma trueBits_step (v w : Word n) (i : Fin n)
    (hv : v i = false) (hw : w i = true)
    (h : ∀ j, j ≠ i → v j = w j) :
    (trueBits w).card = (trueBits v).card + 1 := by
  have heq : trueBits w = insert i (trueBits v) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [trueBits, hw]
    · simp [trueBits, hj, h j hj]
  have hi : i ∉ trueBits v := by
    simp [trueBits, hv]
  rw [heq, Finset.card_insert_of_notMem hi]

private lemma parity_ne_of_hamming_one {v w : Word n}
    (h : hammingDist v w = 1) :
    (trueBits v).card % 2 ≠ (trueBits w).card % 2 := by
  obtain ⟨i, hi⟩ := (hamming_one_iff v w).mp h
  have hne : v i ≠ w i := (hi i).mpr rfl
  have hagree (j : Fin n) (hj : j ≠ i) : v j = w j := by
    by_contra hd
    exact hj ((hi j).mp hd)
  cases hv : v i <;> cases hw : w i
  · exact (hne (hv.trans hw.symm)).elim
  · have hc := trueBits_step v w i hv hw hagree
    omega
  · have hc := trueBits_step w v i hw hv (fun j hj => (hagree j hj).symm)
    omega
  · exact (hne (hv.trans hw.symm)).elim

private lemma separated_of_same_parity (T : Finset (Word n))
    (h : ∀ v ∈ T, ∀ w ∈ T, (trueBits v).card % 2 = (trueBits w).card % 2) :
    separated 2 T := by
  intro v hv w hw hvw
  have hpos : 0 < hammingDist v w := by
    unfold hammingDist
    apply Finset.card_pos.mpr
    by_contra hempty
    apply hvw
    funext j
    by_contra hj
    exact hempty ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hne : hammingDist v w ≠ 1 := by
    intro hd
    exact parity_ne_of_hamming_one hd (h v hv w hw)
  omega

private lemma card_le_maxSeparated_of_same_parity
    (S T : Finset (Word n)) (hsub : T ⊆ S)
    (h : ∀ v ∈ T, ∀ w ∈ T, (trueBits v).card % 2 = (trueBits w).card % 2) :
    T.card ≤ maxSeparated 2 S := by
  unfold maxSeparated
  apply Finset.le_sup
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hsub, separated_of_same_parity T h⟩

private lemma parity_lower_bound (S : Finset (Word n)) :
    S.card ≤ 2 * maxSeparated 2 S := by
  let P : Word n → Prop := fun v => (trueBits v).card % 2 = 0
  have h₀ : (S.filter P).card ≤ maxSeparated 2 S := by
    apply card_le_maxSeparated_of_same_parity S (S.filter P) (Finset.filter_subset _ _)
    intro v hv w hw
    have hv' : (trueBits v).card % 2 = 0 := (Finset.mem_filter.mp hv).2
    have hw' : (trueBits w).card % 2 = 0 := (Finset.mem_filter.mp hw).2
    exact hv'.trans hw'.symm
  have h₁ : (S.filter (fun v => ¬ P v)).card ≤ maxSeparated 2 S := by
    apply card_le_maxSeparated_of_same_parity S (S.filter (fun v => ¬ P v))
      (Finset.filter_subset _ _)
    intro v hv w hw
    have hv' : (trueBits v).card % 2 ≠ 0 := (Finset.mem_filter.mp hv).2
    have hw' : (trueBits w).card % 2 ≠ 0 := (Finset.mem_filter.mp hw).2
    omega
  calc
    S.card = (S.filter P).card + (S.filter (fun v => ¬ P v)).card := by
      symm
      apply Finset.card_filter_add_card_filter_not
    _ ≤ maxSeparated 2 S + maxSeparated 2 S := Nat.add_le_add h₀ h₁
    _ = 2 * maxSeparated 2 S := (two_mul _).symm

private lemma hamming_flipAt_one (v : Word n) (i : Fin n) :
    hammingDist v (flipAt v i) = 1 := by
  apply (hamming_one_iff v (flipAt v i)).mpr
  refine ⟨i, ?_⟩
  intro j
  by_cases hj : j = i
  · subst j
    cases hb : v i <;> simp [flipAt, hb]
  · simp [flipAt, Function.update_of_ne hj, hj]

theorem separated_card_bound (hn : 1 ≤ n) (T : Finset (Word n))
    (hT : separated 2 T) : T.card ≤ 2^(n-1) := by
  let i : Fin n := ⟨0, by omega⟩
  let f : Word n → Word n := fun v => flipAt v i
  have hinj : Function.Injective f := by
    intro v w h
    have he := congrArg f h
    simpa only [f, flip_twice] using he
  have hdisj : Disjoint T (T.image f) := by
    apply Finset.disjoint_left.mpr
    intro w hw him
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp him
    have hd : hammingDist v (f v) = 1 := hamming_flipAt_one v i
    have hne : v ≠ f v := by
      intro he
      rw [← he] at hd
      simp [hammingDist] at hd
    have hsep := hT v hv (f v) hw hne
    omega
  have hcard : T.card + T.card ≤ 2^n := by
    calc
      T.card + T.card = (T ∪ T.image f).card := by
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ hinj]
      _ ≤ Fintype.card (Word n) := Finset.card_le_univ _
      _ = 2^n := by simp [Word, Fintype.card_fun]
  have hp : (2 : ℕ)^n = 2^(n-1) * 2 := by
    calc
      (2 : ℕ)^n = 2^((n-1)+1) := by rw [Nat.sub_add_cancel hn]
      _ = 2^(n-1) * 2 := pow_succ _ _
  rw [hp] at hcard
  omega

theorem independence_bounds (hn : 1 ≤ n) (S : Finset (Word n)) :
    S.card ≤ 2 * maxSeparated 2 S ∧ maxSeparated 2 S ≤ 2^(n-1) := by
  constructor
  · exact parity_lower_bound S
  · unfold maxSeparated
    apply Finset.sup_le
    intro T hT
    exact separated_card_bound hn T (Finset.mem_filter.mp hT).2

end NearCube
