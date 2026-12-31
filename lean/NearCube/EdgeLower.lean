-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

private def lightWord {m : ℕ} (u : Euc m) : Word m :=
  fun i => decide (u i < 0)

private lemma interior_coord_strict {m : ℕ} {F : Set (Euc m)}
    (hF : F ⊆ unitCube m) {x : Euc m} (hx : x ∈ interior F) (i : Fin m) :
    x i ∈ Set.Ioo (0 : ℝ) 1 := by
  let u : Euc m := WithLp.toLp 2 (fun _ : Fin m => (1 : ℝ))
  let f : ℝ → Euc m := fun t => x + (t - x i) • u
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hsub : f ⁻¹' interior F ⊆ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    have htF : f t ∈ interior F := ht
    have hb : f t i ∈ Set.Icc (0 : ℝ) 1 := hF (interior_subset htF) i
    have heq : f t i = t := by
      change x i + (t - x i) * (1 : ℝ) = t
      ring
    rw [heq] at hb
    exact hb
  rw [← interior_Icc]
  apply interior_maximal hsub (isOpen_interior.preimage hf)
  change f (x i) ∈ interior F
  simpa [f] using hx

private lemma lightWord_fixed {m : ℕ} {F : Set (Euc m)}
    (hF : F ⊆ unitCube m) {u x : Euc m} (hu : Illuminates F u x)
    (w : Word m) (i : Fin m) (hi : x i = cubeCorner w i) :
    lightWord u i = w i := by
  obtain ⟨_, t, ht, hx⟩ := hu
  have hb := interior_coord_strict hF hx i
  change 0 < x i + t * u i ∧ x i + t * u i < 1 at hb
  change x i = (if w i then (1 : ℝ) else 0) at hi
  rw [hi] at hb
  change decide (u i < 0) = w i
  cases hw : w i with
  | false =>
    have hp : 0 < t * u i := by
      simpa [hw] using hb.1
    have hn : ¬ u i < 0 := by
      intro hneg
      exact (not_lt_of_ge hp.le) (mul_neg_of_pos_of_neg ht hneg)
    simp [hn]
  | true =>
    have hp : 1 + t * u i < 1 := by
      simpa [hw] using hb.2
    have hn : u i < 0 := by
      by_contra! hnonneg
      linarith only [hp, mul_nonneg ht.le hnonneg]
    simp [hn]

theorem two_le_hamming_of_edge {m : ℕ} {v w a : Word m} {i : Fin m}
    (hi : v i ≠ w i) (ha : ∀ j, j ≠ i → a j = v j)
    (hav : a ≠ v) (haw : a ≠ w) :
    2 ≤ hammingDist v w := by
  have hai : a i ≠ v i := by
    intro heq
    apply hav
    funext j
    by_cases hji : j = i
    · subst j
      exact heq
    · exact ha j hji
  have hbool : ∀ b c d : Bool, b ≠ c → d ≠ b → d = c := by
    intro b c d
    cases b <;> cases c <;> cases d <;> simp
  have hai' : a i = w i := hbool _ _ _ hi hai
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ w j := by
    by_contra! heq
    exact haw (funext heq)
  have hji : j ≠ i := by
    intro heq
    subst j
    exact hj hai'
  have hj' : v j ≠ w j := by
    rw [← ha j hji]
    exact hj
  have hcard : ({j, i} : Finset (Fin m)).card = 2 := by
    simp [hji]
  rw [← hcard]
  unfold hammingDist
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩

theorem open_edges_lower {m : ℕ} (hm : 1 ≤ m) {F : Set (Euc m)} (h : IsConvexBody F)
    (hF : F ⊆ unitCube m) (he : meetsOpenEdges F) :
    2^m ≤ illuminationNumber F + maxSeparated 2 (absent F) := by
  haveI : Nontrivial (Euc m) := by
    refine ⟨⟨cubeCorner (fun _ : Fin m => false),
      cubeCorner (fun _ : Fin m => true), ?_⟩⟩
    intro heq
    have hft : false = true :=
      congrFun (cubeCorner_injective m heq) ⟨0, hm⟩
    cases hft
  obtain ⟨U, hcard, hU⟩ := exists_minLights_attained h h.frontier_subset
  have hAll : IlluminatesSet F U F := by
    apply illuminates_of_illuminates_extremePoints h
    intro x hx
    exact hU x (h.extremePoints_subset_frontier hx)
  let B : Finset (Word m) := U.image lightWord
  let A : Finset (Word m) := Finset.univ \ B
  have hit (x : Euc m) (hx : x ∈ F) (w : Word m) :
      ∃ a ∈ B, ∀ i, x i = cubeCorner w i → a i = w i := by
    obtain ⟨u, hu, hill⟩ := hAll x hx
    refine ⟨lightWord u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, ?_⟩
    intro i hi
    exact lightWord_fixed hF hill w i hi
  have hA : A ⊆ absent F := by
    intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hmem
    obtain ⟨a, ha, heq⟩ := hit (cubeCorner w) hmem w
    have haw : a = w := funext (fun i => heq i rfl)
    exact (Finset.mem_sdiff.mp hw).2 (haw ▸ ha)
  have hsep : separated 2 A := by
    intro v hv w hw hvw
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ w i := by
      by_contra! heq
      exact hvw (funext heq)
    obtain ⟨x, hx, _, hfix⟩ := he v i
    obtain ⟨a, ha, heq⟩ := hit x hx v
    refine two_le_hamming_of_edge (a := a) hi ?_ ?_ ?_
    · intro j hj
      exact heq j (hfix j hj)
    · intro hav
      exact (Finset.mem_sdiff.mp hv).2 (hav ▸ ha)
    · intro haw
      exact (Finset.mem_sdiff.mp hw).2 (haw ▸ ha)
  have hmax : A.card ≤ maxSeparated 2 (absent F) := by
    have hmem : A ∈ (absent F).powerset.filter (separated 2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hsep⟩
    exact Finset.le_sup (f := Finset.card) hmem
  have hB : B.card ≤ illuminationNumber F := by
    calc
      B.card ≤ U.card := Finset.card_image_le
      _ = illuminationNumber F := hcard
  have huniv : (Finset.univ : Finset (Word m)).card = 2 ^ m := by
    simp [Word, Fintype.card_fun]
  have hcount : A.card = 2 ^ m - B.card := by
    unfold A
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), huniv]
  omega

end NearCube
