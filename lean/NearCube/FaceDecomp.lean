-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

private lemma outside_max {m : ℕ} (f : Fin m → ℝ) (H : Finset (Fin m))
    (hH : H.card < m) :
    ∃ j ∉ H, ∀ i ∉ H, f i ≤ f j := by
  have hne : (Finset.univ \ H).Nonempty := by
    by_contra h
    have hsub : (Finset.univ : Finset (Fin m)) ⊆ H := by
      intro i hi
      by_contra hi'
      exact h ⟨i, Finset.mem_sdiff.mpr ⟨hi, hi'⟩⟩
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    exact (not_le_of_gt hH) hle
  obtain ⟨j, hj, hmax⟩ :=
    Finset.exists_max_image (Finset.univ \ H) f hne
  refine ⟨j, (Finset.mem_sdiff.mp hj).2, ?_⟩
  intro i hi
  exact hmax i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)

private lemma largest_coordinates {m k : ℕ} (f : Fin m → ℝ) (hk : k < m) :
    ∃ H : Finset (Fin m), H.card = k ∧
      ∀ i ∈ H, ∀ j ∉ H, f j ≤ f i := by
  induction k with
  | zero =>
    exact ⟨∅, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨H, hH, hsep⟩ := ih (by omega)
    obtain ⟨j, hj, hmax⟩ := outside_max f H (by omega)
    refine ⟨insert j H, ?_, ?_⟩
    · simp [hj, hH]
    · intro i hi l hl
      have hl' : l ∉ H := fun h => hl (Finset.mem_insert.mpr (Or.inr h))
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hmax l hl'
      · exact hsep i hi' l hl'

private lemma scaled_unit {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, t * u = a := by
  by_cases ht : t = 0
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    linarith only [ha, hat, ht]
  · have ht' : 0 < t := lt_of_le_of_ne (ha.trans hat) (Ne.symm ht)
    refine ⟨a / t, ⟨div_nonneg ha ht'.le, ?_⟩, ?_⟩
    · exact (div_le_iff₀ ht').mpr (by simpa using hat)
    · rw [mul_comm, div_mul_cancel₀ _ ht]

private lemma endpoint_prescription {a t : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (h : endpointDist a ≤ t) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, a = t * u ∨ a = t * u + (1 - t) := by
  unfold endpointDist at h
  rcases min_le_iff.mp h with h | h
  · obtain ⟨u, hu, he⟩ := scaled_unit ha.1 h
    exact ⟨u, hu, Or.inl he.symm⟩
  · obtain ⟨u, hu, he⟩ := scaled_unit (sub_nonneg.mpr ha.2) h
    refine ⟨1 - u, ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩, Or.inr ?_⟩
    linarith only [he]

theorem face_decomp {m k : ℕ} (hk : k < m) {F : Set (Euc m)}
    (hF : F ⊆ unitCube m)
    (fill : ∀ H : Finset (Fin m), H.card = k → ∀ y ∈ unitCube m, ∃ x ∈ F,
      ∀ i ∉ H, x i = y i)
    {z : Euc m} (hz : z ∈ F) :
    ∃ (H : Finset (Fin m)) (t : ℝ) (x y : Euc m), H.card = k ∧
      0 ≤ t ∧ t ≤ 1/2 ∧ x ∈ F ∧ y ∈ unitCube m ∧ z = t • x + (1-t) • y ∧
      ∀ i ∉ H, y i = 0 ∨ y i = 1 := by
  have hzc : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1 := hF hz
  obtain ⟨H, hH, hsep⟩ :=
    largest_coordinates (fun i => endpointDist (z i)) hk
  obtain ⟨j, hj, hmax⟩ :=
    outside_max (fun i => endpointDist (z i)) H (by omega)
  let t := endpointDist (z j)
  have ht0 : 0 ≤ t :=
    le_min (hzc j).1 (sub_nonneg.mpr (hzc j).2)
  have ht1 : t ≤ 1 / 2 := by
    have hleft : t ≤ z j := min_le_left _ _
    have hright : t ≤ 1 - z j := min_le_right _ _
    linarith only [hleft, hright]
  have hden : 0 < 1 - t := by
    linarith only [ht1]
  have hchoice : ∀ i : Fin m, ∃ u ∈ Set.Icc (0 : ℝ) 1,
      i ∉ H → z i = t * u ∨ z i = t * u + (1 - t) := by
    intro i
    by_cases hi : i ∈ H
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun hn => (hn hi).elim⟩
    · obtain ⟨v, hv, he⟩ := endpoint_prescription (hzc i) (hmax i hi)
      exact ⟨v, hv, fun _ => he⟩
  choose u hu hfix using hchoice
  let w : Euc m := WithLp.toLp 2 u
  have hw : w ∈ unitCube m := by
    intro i
    exact hu i
  obtain ⟨x, hx, hfill⟩ := fill H hH w hw
  have hxc : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := hF hx
  let y : Euc m :=
    WithLp.toLp 2 (fun i : Fin m => (z i - t * x i) / (1 - t))
  have hy_val (i : Fin m) :
      y i = (z i - t * x i) / (1 - t) := rfl
  have hbinary : ∀ i ∉ H, y i = 0 ∨ y i = 1 := by
    intro i hi
    have he : x i = u i := hfill i hi
    have h := hfix i hi
    rw [← he] at h
    rw [hy_val i]
    rcases h with h | h
    · left
      apply (div_eq_iff hden.ne').mpr
      linarith only [h]
    · right
      apply (div_eq_iff hden.ne').mpr
      linarith only [h]
  have hy : y ∈ unitCube m := by
    intro i
    by_cases hi : i ∈ H
    · have hti : t ≤ min (z i) (1 - z i) := hsep i hi j hj
      have hlo : t ≤ z i := hti.trans (min_le_left _ _)
      have hup : t ≤ 1 - z i := hti.trans (min_le_right _ _)
      have hmul0 := mul_nonneg ht0 (hxc i).1
      have hmul1 := mul_le_mul_of_nonneg_left (hxc i).2 ht0
      rw [hy_val i]
      constructor
      · exact div_nonneg (by linarith only [hlo, hmul1]) hden.le
      · apply (div_le_iff₀ hden).mpr
        linarith only [hup, hmul0]
    · rcases hbinary i hi with h | h <;> simp [h, Set.mem_Icc]
  refine ⟨H, t, x, y, hH, ht0, ht1, hx, hy, ?_, hbinary⟩
  ext i
  change z i = t * x i + (1 - t) * y i
  rw [hy_val i, mul_comm (1 - t), div_mul_cancel₀ _ hden.ne']
  ring

end NearCube
