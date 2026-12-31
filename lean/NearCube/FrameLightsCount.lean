-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.FrameData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private lemma missing_corner_gap (h : IsConvexBody K) (v : Word n)
    (hv : cubeCorner v ∉ K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ K, ∃ i : Fin n, ρ/2 < |x i - cubeCorner v i| := by
  let L : Euc n →ₗ[ℝ] Coords n :=
    { toFun := fun x i => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : Euc n → ℝ := fun x => ‖L x - L (cubeCorner v)‖
  have hf : Continuous f :=
    (L.continuous_of_finiteDimensional.sub continuous_const).norm
  obtain ⟨y, hy, hmin⟩ := h.isCompact.exists_isMinOn h.nonempty hf.continuousOn
  have hne : L y ≠ L (cubeCorner v) := by
    intro he
    have heq : y = cubeCorner v := by
      ext i
      exact congrFun he i
    apply hv
    rw [← heq]
    exact hy
  have hpos : 0 < f y := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  refine ⟨f y, hpos, ?_⟩
  intro x hx
  by_contra! hsmall
  have hle : f x ≤ f y / 2 := by
    change ‖L x - L (cubeCorner v)‖ ≤ f y / 2
    apply (pi_norm_le_iff_of_nonneg (half_pos hpos).le).mpr
    intro i
    change ‖x i - cubeCorner v i‖ ≤ f y / 2
    rw [Real.norm_eq_abs]
    exact hsmall i
  have hminx : f y ≤ f x := hmin hx
  exact (not_le_of_gt (half_lt_self hpos)) (hminx.trans hle)

theorem uniform_corner_gap (h : IsConvexBody K) (A : Finset (Word n))
    (hm : A ⊆ absent K) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ v ∈ A, ∀ x ∈ K, ∃ i : Fin n, δ/2 < |x i - cubeCorner v i| := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨1/2, by norm_num, by norm_num, ?_⟩
    simp
  | insert v A _ ih =>
    have hvK : cubeCorner v ∉ K :=
      (Finset.mem_filter.mp (hm (Finset.mem_insert_self v A))).2
    have hmA : A ⊆ absent K := by
      intro w hw
      exact hm (Finset.mem_insert.mpr (Or.inr hw))
    obtain ⟨ρ, hρ, hρK⟩ := missing_corner_gap h v hvK
    obtain ⟨δ, hδ, hδ1, hδK⟩ := ih hmA
    refine ⟨min ρ δ, lt_min hρ hδ,
      lt_of_le_of_lt (min_le_right _ _) hδ1, ?_⟩
    intro w hw x hx
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · obtain ⟨i, hi⟩ := hρK x hx
      refine ⟨i, ?_⟩
      linarith [min_le_left ρ δ]
    · obtain ⟨i, hi⟩ := hδK w hw' x hx
      refine ⟨i, ?_⟩
      linarith [min_le_right ρ δ]

private lemma flip_diff_index (v : Word n) (i j : Fin n)
    (hd : v j ≠ flipAt v i j) : j = i := by
  by_contra hji
  exact hd (by simp [flipAt, hji])

private lemma flip_outside_separated {A : Finset (Word n)}
    (ha : separated 2 A) {v : Word n} (hv : v ∈ A) (i : Fin n) :
    flipAt v i ∉ A := by
  intro hw
  have hne : v ≠ flipAt v i := by
    intro he
    have hi := congrFun he i
    cases hvi : v i <;> simp [flipAt, hvi] at hi
  have hd := ha v hv (flipAt v i) hw hne
  have hdist : hammingDist v (flipAt v i) ≤ 1 := by
    unfold hammingDist
    calc
      _ ≤ ({i} : Finset (Fin n)).card := by
        apply Finset.card_le_card
        intro j hj
        exact Finset.mem_singleton.mpr
          (flip_diff_index v i j (Finset.mem_filter.mp hj).2)
      _ = 1 := Finset.card_singleton _
  omega

theorem service_saving (hn : 1 ≤ n) (h : IsConvexBody K) (ho : K ⊆ unitCube n)
    {b : ℕ} (hs : serves K b) {A : Finset (Word n)} (hm : A ⊆ absent K)
    (ha : separated 2 A) (hj : ∀ w ∉ A, (flipsInto w A).card ≤ b) :
    illuminationNumber K + A.card ≤ 2^n := by
  obtain ⟨δ, hδ, hδ1, hgap⟩ := uniform_corner_gap h A hm
  let R : Finset (Word n) := Finset.univ \ A
  let D : Word n → Euc n := fun w => light w (flipsInto w A) δ
  have hcov : IlluminatesSet K (R.image D) (frontier K) := by
    intro x hx
    have hxK : x ∈ K := h.frontier_subset hx
    obtain ⟨v, hv⟩ := nearest_exists (ho hxK)
    have useLabel : ∀ w : Word n, w ∉ A →
        (∀ i, v i ≠ w i → i ∈ flipsInto w A ∧ δ/2 < |x i - cubeCorner v i|) →
        ∃ u ∈ R.image D, Illuminates K u x := by
      intro w hw hbits
      have hwR : w ∈ R :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩
      refine ⟨D w, Finset.mem_image.mpr ⟨w, hwR, rfl⟩, ?_⟩
      exact hs δ hδ hδ1 x hx v hv w (flipsInto w A) (hj w hw) hbits
    by_cases hva : v ∈ A
    · obtain ⟨i, hi⟩ := hgap v hva x hxK
      apply useLabel (flipAt v i) (flip_outside_separated ha hva i)
      intro j hdiff
      have hji := flip_diff_index v i j hdiff
      subst j
      refine ⟨?_, hi⟩
      simp [flipsInto, flip_twice, hva]
    · exact useLabel v hva (fun _ hne => (hne rfl).elim)
  have hnum : illuminationNumber K ≤ R.card :=
    (minLights_le_of_illuminatesSet hcov).trans Finset.card_image_le
  calc
    illuminationNumber K + A.card ≤ R.card + A.card :=
      Nat.add_le_add hnum (le_refl _)
    _ = (Finset.univ : Finset (Word n)).card := by
      unfold R
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A),
        Nat.sub_add_cancel (Finset.card_le_card (Finset.subset_univ A))]
    _ = 2^n := by simp [Word, Fintype.card_fun]

end NearCube
