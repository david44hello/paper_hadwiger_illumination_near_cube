-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PatchData
public import NearCube.ZeroThreshold

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K X : Set (Euc n)} {w : Word n} {i j : Fin n}
  {G : Finset (Word n)} {p : Word n → Euc n} {γ β η q : ℝ} {f : Coords n}

private def patchNeighborhood (C : Finset (Word n)) (s : ℕ) : Finset (Word n) :=
  C.biUnion fun c => Finset.univ.filter fun v : Word n => hammingDist v c ≤ s

private lemma mem_patchNeighborhood {C : Finset (Word n)} {s : ℕ} :
    w ∈ patchNeighborhood C s ↔ ∃ c ∈ C, hammingDist w c ≤ s := by
  simp [patchNeighborhood]

private lemma patchNeighborhood_card (C : Finset (Word n)) (s : ℕ) :
    (patchNeighborhood C s).card ≤ C.card * hammingVolume n s := by
  unfold patchNeighborhood
  calc
    _ ≤ ∑ c ∈ C, (Finset.univ.filter fun v : Word n => hammingDist v c ≤ s).card := by
      apply Finset.card_biUnion_le
    _ = C.card * hammingVolume n s := by
      simp [hamming_layers, nsmul_eq_mul]

private lemma patch_middle_bound (a b c : Word n) :
    hammingDist a c ≤ hammingDist b a + hammingDist b c := by
  have hsub : (Finset.univ.filter fun j => a j ≠ c j) ⊆
      (Finset.univ.filter fun j => b j ≠ a j) ∪
      (Finset.univ.filter fun j => b j ≠ c j) := by
    intro j hj
    have hac : a j ≠ c j := (Finset.mem_filter.mp hj).2
    apply Finset.mem_union.mpr
    by_cases hba : b j = a j
    · exact Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun hbc => hac (hba.symm.trans hbc)⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩)
  unfold hammingDist
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma patch_flip_bound (w c : Word n) (i : Fin n) :
    hammingDist (flipAt w i) c ≤ hammingDist w c + 1 := by
  have hsub : (Finset.univ.filter fun j => flipAt w i j ≠ c j) ⊆
      insert i (Finset.univ.filter fun j => w j ≠ c j) := by
    intro j hj
    apply Finset.mem_insert.mpr
    by_cases he : j = i
    · exact Or.inl he
    · right
      have hne : flipAt w i j ≠ c j := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa only [flipAt, Function.update_of_ne he] using hne
  unfold hammingDist
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private lemma patch_far_disjoint {A C : Finset (Word n)}
    (hA : A ⊆ patchNeighborhood C 2)
    (hw : w ∉ patchNeighborhood C 5) (i : Fin n) :
    Disjoint A (patch w i) := by
  apply Finset.disjoint_left.mpr
  intro v hv hvp
  obtain ⟨c, hc, hd⟩ := mem_patchNeighborhood.mp (hA hv)
  apply hw
  refine mem_patchNeighborhood.mpr ⟨c, hc, ?_⟩
  rcases (Finset.mem_filter.mp hvp).2 with hvw | hvw
  · have ht := patch_middle_bound w v c
    omega
  · have ht := patch_middle_bound (flipAt w i) v c
    have hf := patch_flip_bound (flipAt w i) c i
    rw [flip_twice] at hf
    omega

private lemma exists_word_orthant (x : Euc n) :
    ∃ w : Word n, orthant w x := by
  refine ⟨fun j => decide (0 ≤ x j), ?_⟩
  intro j
  change 0 ≤ (if decide (0 ≤ x j) = true then (1 : ℝ) else -1) * x j
  by_cases hj : 0 ≤ x j
  · simp [hj]
  · simp [hj, (lt_of_not_ge hj).le]

private def patchAdmissible (K : Set (Euc n)) (A : Finset (Word n)) : Prop :=
  ∃ (C : Finset (Word n)) (U : Finset (Euc n)),
    C.card + 2 * U.card ≤ 2 * A.card ∧
    IlluminatesSet K U (sector K A) ∧
    A ⊆ patchNeighborhood C 2

private lemma patchAdmissible_empty (K : Set (Euc n)) :
    patchAdmissible K ∅ := by
  refine ⟨∅, ∅, by simp, ?_, Finset.empty_subset _⟩
  rintro x ⟨_, a, ha, _⟩
  simp at ha

private lemma patchAdmissible_extend {A : Finset (Word n)}
    (hA : patchAdmissible K A) (hd : Disjoint A (patch w i))
    {V : Finset (Euc n)} (hv : V.card < (patch w i).card)
    (hV : IlluminatesSet K V (sector K (patch w i))) :
    patchAdmissible K (A ∪ patch w i) := by
  obtain ⟨C, U, hb, hU, hC⟩ := hA
  refine ⟨C ∪ {w, flipAt w i}, U ∪ V, ?_, ?_, ?_⟩
  · have hc := Finset.card_union_le C ({w, flipAt w i} : Finset (Word n))
    have hu := Finset.card_union_le U V
    have hp : ({w, flipAt w i} : Finset (Word n)).card ≤ 2 := by
      calc
        _ ≤ ({flipAt w i} : Finset (Word n)).card + 1 :=
          Finset.card_insert_le _ _
        _ = 2 := by simp
    have ha := Finset.card_union_of_disjoint hd
    omega
  · rintro x ⟨hx, a, ha, ho⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨u, hu, hux⟩ := hU x ⟨hx, a, ha, ho⟩
      exact ⟨u, Finset.mem_union.mpr (Or.inl hu), hux⟩
    · obtain ⟨v, hv', hvx⟩ := hV x ⟨hx, a, ha, ho⟩
      exact ⟨v, Finset.mem_union.mpr (Or.inr hv'), hvx⟩
  · intro a ha
    apply mem_patchNeighborhood.mpr
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨c, hc, hd'⟩ := mem_patchNeighborhood.mp (hC ha)
      exact ⟨c, Finset.mem_union.mpr (Or.inl hc), hd'⟩
    · rcases (Finset.mem_filter.mp ha).2 with ha | ha
      · exact ⟨w, by simp, ha⟩
      · exact ⟨flipAt w i, by simp, ha⟩

private lemma failed_of_patchAdmissible_max {A : Finset (Word n)}
    (hA : patchAdmissible K A)
    (hmax : ∀ B : Finset (Word n), patchAdmissible K B → B.card ≤ A.card)
    (hd : Disjoint A (patch w i)) :
    failed K w i := by
  intro V hv
  by_contra hmiss
  have hV : IlluminatesSet K V (sector K (patch w i)) := by
    intro x hx
    by_contra hno
    exact hmiss ⟨x, hx, fun v hv' hvx => hno ⟨v, hv', hvx⟩⟩
  have hext := patchAdmissible_extend hA hd hv hV
  have hle := hmax (A ∪ patch w i) hext
  have hcard := Finset.card_union_of_disjoint hd
  omega

private lemma patch_center_bound
    (hs : ∀ w : Word n, ∀ x ∈ frontier K, orthant w x → Illuminates K (diagonal w) x)
    {A C : Finset (Word n)} {U : Finset (Euc n)}
    (hb : C.card + 2 * U.card ≤ 2 * A.card)
    (hU : IlluminatesSet K U (sector K A)) :
    C.card ≤ 2 * deficit K := by
  let R : Finset (Euc n) := Aᶜ.image (@diagonal n)
  have hall : IlluminatesSet K (U ∪ R) (frontier K) := by
    intro x hx
    obtain ⟨a, ho⟩ := exists_word_orthant x
    by_cases ha : a ∈ A
    · obtain ⟨u, hu, hux⟩ := hU x ⟨hx, a, ha, ho⟩
      exact ⟨u, Finset.mem_union.mpr (Or.inl hu), hux⟩
    · have hr : diagonal a ∈ R :=
        Finset.mem_image.mpr ⟨a, Finset.mem_compl.mpr ha, rfl⟩
      exact ⟨diagonal a, Finset.mem_union.mpr (Or.inr hr), hs a x hx ho⟩
  have hnum : illuminationNumber K ≤ (U ∪ R).card :=
    minLights_le_of_illuminatesSet hall
  have hur := Finset.card_union_le U R
  have hr : R.card ≤ Aᶜ.card := Finset.card_image_le
  have hwords : Fintype.card (Word n) = 2 ^ n := by
    simp [Word, Fintype.card_fun]
  have hle := Finset.card_le_univ A
  rw [hwords] at hle
  have hcomp : Aᶜ.card = 2 ^ n - A.card := by
    rw [Finset.card_compl, hwords]
  unfold deficit
  omega

private lemma exists_max_patchAdmissible (K : Set (Euc n)) :
    ∃ A : Finset (Word n), patchAdmissible K A ∧
      ∀ B : Finset (Word n), patchAdmissible K B → B.card ≤ A.card := by
  let F := (Finset.univ : Finset (Finset (Word n))).filter (patchAdmissible K)
  have hne : F.Nonempty := by
    exact ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, patchAdmissible_empty K⟩⟩
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image F Finset.card hne
  refine ⟨A, (Finset.mem_filter.mp hA).2, ?_⟩
  intro B hB
  exact hmax B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)

theorem patch_select (h : IsConvexBody K)
    (hs : ∀ w : Word n, ∀ x ∈ frontier K, orthant w x → Illuminates K (diagonal w) x) :
    ∃ G T : Finset (Word n), Gᶜ.card ≤ 2 * deficit K * hammingVolume n 5 ∧
      Tᶜ.card ≤ 2 * deficit K * hammingVolume n 6 ∧ T ⊆ G ∧
      (∀ w ∈ T, ∀ i, flipAt w i ∈ G) ∧ (∀ w ∈ G, ∀ i, failed K w i) := by
  obtain ⟨A, hA, hmax⟩ := exists_max_patchAdmissible K
  have hfail : ∀ (w : Word n) (i : Fin n), Disjoint A (patch w i) → failed K w i :=
    fun _ _ hd => failed_of_patchAdmissible_max hA hmax hd
  obtain ⟨C, U, hb, hU, hsub⟩ := hA
  have hc := patch_center_bound hs hb hU
  refine ⟨(patchNeighborhood C 5)ᶜ, (patchNeighborhood C 6)ᶜ,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [compl_compl]
    exact (patchNeighborhood_card C 5).trans (Nat.mul_le_mul_right _ hc)
  · rw [compl_compl]
    exact (patchNeighborhood_card C 6).trans (Nat.mul_le_mul_right _ hc)
  · intro v hv
    apply Finset.mem_compl.mpr
    intro hnear
    obtain ⟨c, hmem, hd⟩ := mem_patchNeighborhood.mp hnear
    apply Finset.mem_compl.mp hv
    exact mem_patchNeighborhood.mpr ⟨c, hmem, by omega⟩
  · intro v hv i
    apply Finset.mem_compl.mpr
    intro hnear
    obtain ⟨c, hmem, hd⟩ := mem_patchNeighborhood.mp hnear
    have hf := patch_flip_bound (flipAt v i) c i
    rw [flip_twice] at hf
    apply Finset.mem_compl.mp hv
    exact mem_patchNeighborhood.mpr ⟨c, hmem, by omega⟩
  · intro v hv i
    exact hfail v i (patch_far_disjoint hsub (Finset.mem_compl.mp hv) i)

end NearCube
