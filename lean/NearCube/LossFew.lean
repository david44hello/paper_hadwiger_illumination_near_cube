-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FrameData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)}

private lemma exists_light_subset (s : Finset (Fin n)) (f : Fin n → ℝ)
    {r : ℕ} (hr : r ≤ s.card) :
    ∃ t ⊆ s, t.card = r ∧
      (s.card : ℝ) * (∑ i ∈ t, f i) ≤ (r : ℝ) * (∑ i ∈ s, f i) := by
  have hn : (Finset.powersetCard r s).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos hr
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image (Finset.powersetCard r s)
    (fun b => ∑ i ∈ b, f i) hn
  obtain ⟨hts, htc⟩ := Finset.mem_powersetCard.mp ht
  refine ⟨t, hts, htc, ?_⟩
  have hpair : ∀ j ∈ s \ t, ∀ i ∈ t, f i ≤ f j := by
    intro j hj i hi
    obtain ⟨hjs, hjt⟩ := Finset.mem_sdiff.mp hj
    have hj' : j ∉ t.erase i := fun h => hjt (Finset.mem_erase.mp h).2
    have hsub : insert j (t.erase i) ⊆ s := by
      intro k hk
      rcases Finset.mem_insert.mp hk with h | h
      · subst k
        exact hjs
      · exact hts (Finset.mem_erase.mp h).2
    have hcard : (insert j (t.erase i)).card = r := by
      rw [Finset.card_insert_of_notMem hj', Finset.card_erase_add_one hi, htc]
    have hswap : (∑ k ∈ t, f k) ≤ ∑ k ∈ insert j (t.erase i), f k :=
      hmin (insert j (t.erase i)) (Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩)
    rw [Finset.sum_insert hj', ← Finset.add_sum_erase t f hi] at hswap
    exact le_of_add_le_add_right hswap
  have hrest : ((s \ t).card : ℝ) * (∑ i ∈ t, f i) ≤
      (t.card : ℝ) * (∑ j ∈ s \ t, f j) := by
    calc
      _ = ∑ _j ∈ s \ t, ∑ i ∈ t, f i := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ s \ t, (t.card : ℝ) * f j := by
        refine Finset.sum_le_sum ?_
        intro j hj
        calc
          _ ≤ ∑ _i ∈ t, f j := Finset.sum_le_sum (hpair j hj)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by rw [Finset.mul_sum]
  rw [Finset.card_sdiff_of_subset hts,
    Nat.cast_sub (Finset.card_le_card hts)] at hrest
  rw [← htc, ← Finset.sum_sdiff hts]
  linarith only [hrest]

private def flippedLabel (u : Coords n) (A : Finset (Fin n)) : Word n :=
  fun i => if 0 ≤ u i then decide (i ∉ A) else decide (i ∈ A)

private lemma flippedLabel_injective (u : Coords n) :
    Function.Injective (flippedLabel u) := by
  intro A B h
  apply Finset.ext
  intro i
  have hi := congrFun h i
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;>
    by_cases hu : 0 ≤ u i <;> simp [flippedLabel, hu, hA, hB] at hi ⊢

private lemma loss_flippedLabel (u : Coords n) (A : Finset (Fin n)) :
    loss u (cubeCorner (flippedLabel u A)) = ∑ i ∈ A, |u i| := by
  unfold loss
  calc
    _ = ∑ i : Fin n, if i ∈ A then |u i| else 0 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      change max (u i) 0 - u i * (if flippedLabel u A i then (1 : ℝ) else 0) = _
      by_cases hu : 0 ≤ u i
      · by_cases hi : i ∈ A <;>
          simp [flippedLabel, hu, hi, max_eq_left hu, abs_of_nonneg hu]
      · have hu' : u i ≤ 0 := (lt_of_not_ge hu).le
        by_cases hi : i ∈ A <;>
          simp [flippedLabel, hu, hi, max_eq_right hu', abs_of_nonpos hu']
    _ = ∑ i ∈ A, |u i| := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i
      simp

private lemma absent_of_light_subset (u : Coords n) (x : Euc n)
    (hs : ∀ y ∈ K, form u y ≤ form u x)
    (t : Finset (Fin n)) (ht : (∑ i ∈ t, |u i|) < loss u x) :
    2 ^ t.card ≤ (absent K).card := by
  have hsub : t.powerset.image (flippedLabel u) ⊆ absent K := by
    intro w hw
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hw
    unfold absent
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hmem
    have hlt : loss u (cubeCorner (flippedLabel u A)) < loss u x := by
      rw [loss_flippedLabel]
      exact lt_of_le_of_lt
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.mem_powerset.mp hA)
          (fun i _ _ => abs_nonneg (u i))) ht
    have hform := hs _ hmem
    rw [form_apply, form_apply] at hform
    unfold loss at hlt
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hlt
    linarith only [hform, hlt]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (flippedLabel_injective u),
    Finset.card_powerset] at hc
  exact hc

theorem loss_few {r : ℕ} (hr : 4*r+1 ≤ n) (ha : (absent K).card < 2^r) :
    smallLoss K (n-(4*r+1)) := by
  intro x _ u _ hs hpos J hJ
  refine lt_of_not_ge ?_
  intro hbad
  have hsize : 4 * r < (Jᶜ).card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨t, _, htc, hbound⟩ :=
    exists_light_subset Jᶜ (fun i => |u i|) (show r ≤ (Jᶜ).card by omega)
  have hlt : (∑ i ∈ t, |u i|) < loss u x := by
    have hsize' : (4 : ℝ) * (r : ℝ) < ((Jᶜ).card : ℝ) := by
      exact_mod_cast hsize
    refine lt_of_not_ge ?_
    intro hge
    apply not_le_of_gt (mul_lt_mul_of_pos_right hsize' hpos)
    calc
      _ ≤ ((Jᶜ).card : ℝ) * (∑ i ∈ t, |u i|) :=
        mul_le_mul_of_nonneg_left hge (by positivity)
      _ ≤ (r : ℝ) * (∑ i ∈ Jᶜ, |u i|) := hbound
      _ ≤ (r : ℝ) * (4 * loss u x) :=
        mul_le_mul_of_nonneg_left hbad (by positivity)
      _ = _ := by ring
  have hc := absent_of_light_subset u x hs t hlt
  rw [htc] at hc
  exact (not_le_of_gt ha) hc

end NearCube
