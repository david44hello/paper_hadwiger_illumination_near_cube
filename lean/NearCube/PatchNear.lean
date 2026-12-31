-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LocalData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {w v : Word n} {i j : Fin n} {x y p : Euc n}
  {r a A h δ γ η C q β B g : ℝ}

private lemma patch_flip_off (u : Word n) {j k : Fin n} (hk : k ≠ j) :
    flipAt u j k = u k := by
  simp [flipAt, hk]

private lemma patch_flip_on (u : Word n) (j : Fin n) :
    flipAt u j j = (! u j) := by
  simp [flipAt]

private lemma patch_bool_ne {b c : Bool} (hbc : b ≠ c) :
    b = (! c) := by
  cases b <;> cases c <;> simp_all

private lemma patch_two_le {u t : Word n} {j l : Fin n}
    (hjl : j ≠ l) (hj : u j ≠ t j) (hl : u l ≠ t l) :
    2 ≤ hammingDist u t := by
  have hc : ({j, l} : Finset (Fin n)).card = 2 := by
    simp [hjl]
  rw [← hc]
  unfold hammingDist
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases hk with rfl | rfl
  · exact hj
  · exact hl

private lemma patch_classify (v w : Word n) (i : Fin n)
    (hfar : ¬ (2 ≤ hammingDist v w ∧ 2 ≤ hammingDist v (flipAt w i))) :
    (v = w ∨ v = flipAt w i) ∨
    ∃ u, (u = w ∨ u = flipAt w i) ∧ ∃ j, j ≠ i ∧ v = flipAt u j := by
  obtain ⟨u, hu, hd⟩ :
      ∃ u : Word n, (u = w ∨ u = flipAt w i) ∧ ¬ 2 ≤ hammingDist v u := by
    by_cases hw : 2 ≤ hammingDist v w
    · exact ⟨flipAt w i, Or.inr rfl, fun ht => hfar ⟨hw, ht⟩⟩
    · exact ⟨w, Or.inl rfl, hw⟩
  by_cases hdiff : ∃ j, v j ≠ u j
  · obtain ⟨j, hj⟩ := hdiff
    have hv : v = flipAt u j := by
      funext k
      by_cases hk : k = j
      · subst k
        rw [patch_flip_on]
        exact patch_bool_ne hj
      rw [patch_flip_off u hk]
      by_contra hne
      exact hd (patch_two_le hk hne hj)
    by_cases hji : j = i
    · subst j
      left
      rcases hu with hu | hu
      · rw [hu] at hv
        exact Or.inr hv
      · rw [hu, flip_twice] at hv
        exact Or.inl hv
    · exact Or.inr ⟨u, hu, j, hji, hv⟩
  · have hv : v = u := by
      funext k
      by_contra hk
      exact hdiff ⟨k, hk⟩
    rw [hv]
    exact Or.inl hu

theorem patch_double_bounds (u : Word n) {i j l : Fin n}
    (hji : j ≠ i) (hli : l ≠ i) (hlj : l ≠ j) :
    hammingDist (flipAt (flipAt u j) l) u = 2 ∧
    2 ≤ hammingDist (flipAt (flipAt u j) l) (flipAt u i) := by
  have hj : flipAt (flipAt u j) l j ≠ u j := by
    rw [patch_flip_off _ hlj.symm, patch_flip_on]
    cases u j <;> decide
  have hl : flipAt (flipAt u j) l l ≠ u l := by
    rw [patch_flip_on, patch_flip_off _ hlj]
    cases u l <;> decide
  constructor
  · have he :
        (Finset.univ.filter fun k => flipAt (flipAt u j) l k ≠ u k) =
          ({j, l} : Finset (Fin n)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hk
        by_cases hkj : k = j
        · exact Or.inl hkj
        · right
          by_contra hkl
          apply hk
          rw [patch_flip_off _ hkl, patch_flip_off _ hkj]
      · rintro (rfl | rfl)
        · exact hj
        · exact hl
    unfold hammingDist
    rw [he]
    simp [hlj.symm]
  · apply patch_two_le hlj.symm
    · rw [patch_flip_off u hji]
      exact hj
    · rw [patch_flip_off u hli]
      exact hl

theorem patch_near {x : Euc n} (hx : x ∈ residualSet K w i A h B g)
    (hs : ∀ v : Word n, ∀ z ∈ frontier K, orthant v z → Illuminates K (diagonal v) z) :
    (orthant w x ∨ orthant (flipAt w i) x) ∨
    ∃ v, (v = w ∨ v = flipAt w i) ∧ ∃ j, j ≠ i ∧ orthant (flipAt v j) x ∧
      ∀ l, l ≠ i → l ≠ j → ¬ Illuminates K (diagonal (flipAt (flipAt v j) l)) x := by
  rcases hx with ⟨⟨hfront, v, hv, ho⟩, hm⟩
  have hfar : ¬ (2 ≤ hammingDist v w ∧ 2 ≤ hammingDist v (flipAt w i)) := by
    intro hd
    exact hm.2 v hv hd.1 hd.2 (hs v x hfront ho)
  rcases patch_classify v w i hfar with (he | he) | ⟨u, hu, j, hji, he⟩
  · rw [he] at ho
    exact Or.inl (Or.inl ho)
  · rw [he] at ho
    exact Or.inl (Or.inr ho)
  · rw [he] at ho
    refine Or.inr ⟨u, hu, j, hji, ho, ?_⟩
    intro l hli hlj
    obtain ⟨h2, h3⟩ := patch_double_bounds u hji hli hlj
    have hmiss := hm.2 (flipAt (flipAt u j) l)
    rcases hu with hu | hu
    · subst u
      have hmem : flipAt (flipAt w j) l ∈ patch w i := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, Or.inl h2.le⟩
      exact hmiss hmem h2.ge h3
    · subst u
      rw [flip_twice] at h3
      have hmem : flipAt (flipAt (flipAt w i) j) l ∈ patch w i := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, Or.inr h2.le⟩
      exact hmiss hmem h3 h2.ge

end NearCube
