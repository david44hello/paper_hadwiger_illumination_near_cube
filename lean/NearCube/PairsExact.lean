-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ParityHalf

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {p : ℝ}

private lemma pairs_le_max {S T : Finset (Word n)} (hsub : T ⊆ S)
    (hT : separated 2 T) : T.card ≤ maxSeparated 2 S := by
  unfold maxSeparated
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hT⟩)

private lemma pairs_max_attained (S : Finset (Word n)) :
    ∃ T : Finset (Word n), T ⊆ S ∧ separated 2 T ∧ T.card = maxSeparated 2 S := by
  have hempty : separated 2 (∅ : Finset (Word n)) := by
    intro v hv
    exact absurd hv (Finset.notMem_empty v)
  have hne : (S.powerset.filter (separated 2)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S, hempty⟩⟩
  obtain ⟨T, hT, h⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hT
  exact ⟨T, Finset.mem_powerset.mp h1, h2, h.symm⟩

private lemma pairs_dist_flip (v : Word n) (i : Fin n) :
    hammingDist v (flipAt v i) = 1 := by
  unfold hammingDist
  rw [Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  by_cases hj : j = i
  · subst hj
    cases hv : v j <;> simp [flipAt, hv]
  · simp [flipAt, hj]

private lemma pairs_card_univ :
    (Finset.univ : Finset (Word n)).card = 2^n := by
  rw [Finset.card_univ]
  first
    | (simp; done)
    | simp [Word, Fintype.card_fun]

private lemma pairs_two_pow (hn : 1 ≤ n) : (2:ℕ)^n = 2 * 2^(n-1) := by
  rw [← pow_succ', Nat.sub_add_cancel hn]

theorem admissible_pairs (hn : 1 ≤ n) (h a : ℕ) :
    (∃ S : Finset (Word n), S.card = h ∧ maxSeparated 2 S = a) ↔
    a ≤ 2^(n-1) ∧ a ≤ h ∧ h ≤ 2*a := by
  constructor
  · rintro ⟨S, rfl, rfl⟩
    obtain ⟨T, hTS, -, hT⟩ := pairs_max_attained S
    have hb := independence_bounds hn S
    refine ⟨hb.2, ?_, hb.1⟩
    rw [← hT]
    exact Finset.card_le_card hTS
  · rintro ⟨ha, hah, hh⟩
    obtain ⟨T, -, hT, hTc⟩ := pairs_max_attained (Finset.univ : Finset (Word n))
    have hu := (independence_bounds hn (Finset.univ : Finset (Word n))).1
    rw [pairs_card_univ, pairs_two_pow hn] at hu
    have haT : a ≤ T.card := by
      rw [hTc]
      exact ha.trans (Nat.le_of_mul_le_mul_left hu (by norm_num))
    obtain ⟨A, hAT, hAc⟩ := Finset.exists_subset_card_eq haT
    have hle : h - a ≤ A.card := by omega
    obtain ⟨B, hBA, hBc⟩ := Finset.exists_subset_card_eq hle
    have hA : separated 2 A :=
      fun v hv w hw hvw => hT v (hAT hv) w (hAT hw) hvw
    obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hinj : Function.Injective (fun v : Word n => flipAt v i) := by
      intro v w hvw
      have h2 := congrArg (fun u : Word n => flipAt u i) hvw
      simpa only [flip_twice] using h2
    have hne : ∀ v : Word n, v ≠ flipAt v i := by
      intro v hv
      have h1 := pairs_dist_flip v i
      rw [← hv, hammingDist_self] at h1
      omega
    have key : ∀ U : Finset (Word n), separated 2 U →
        ∀ v ∈ U, flipAt v i ∉ U := by
      intro U hU v hv hf
      have h1 := hU v hv _ hf (hne v)
      rw [pairs_dist_flip] at h1
      omega
    have hdisj : Disjoint A (B.image (fun v : Word n => flipAt v i)) := by
      rw [Finset.disjoint_left]
      intro u huA huB
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp huB
      exact key A hA v (hBA hv) huA
    refine ⟨A ∪ B.image (fun v : Word n => flipAt v i), ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj]
      omega
    · apply le_antisymm
      · obtain ⟨U, hUS, hU, hUc⟩ :=
          pairs_max_attained (A ∪ B.image (fun v : Word n => flipAt v i))
        rw [← hUc, ← hAc]
        apply Finset.card_le_card_of_injOn
          (fun u : Word n => if u ∈ A then u else flipAt u i)
        · intro u hu0
          have huU : u ∈ U := hu0
          change (if u ∈ A then u else flipAt u i) ∈ A
          by_cases huA : u ∈ A
          · rw [if_pos huA]
            exact huA
          · rw [if_neg huA]
            rcases Finset.mem_union.mp (hUS huU) with h1 | h1
            · exact absurd h1 huA
            · obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp h1
              have hvu' : flipAt v i = u := hvu
              rw [← hvu', flip_twice]
              exact hBA hv
        · intro u hu0 w hw0 huw
          have huU : u ∈ U := hu0
          have hwU : w ∈ U := hw0
          change (if u ∈ A then u else flipAt u i) =
            (if w ∈ A then w else flipAt w i) at huw
          by_cases huA : u ∈ A
          · by_cases hwA : w ∈ A
            · rw [if_pos huA, if_pos hwA] at huw
              exact huw
            · rw [if_pos huA, if_neg hwA] at huw
              exact (key U hU w hwU (by rw [← huw]; exact huU)).elim
          · by_cases hwA : w ∈ A
            · rw [if_neg huA, if_pos hwA] at huw
              exact (key U hU u huU (by rw [huw]; exact hwU)).elim
            · rw [if_neg huA, if_neg hwA] at huw
              exact hinj huw
      · rw [← hAc]
        exact pairs_le_max Finset.subset_union_left hA

end NearCube
