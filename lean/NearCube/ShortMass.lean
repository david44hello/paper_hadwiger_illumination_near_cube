-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ShortData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

theorem short_layer_card (m s : ℕ) : (shortLayer m s).card = m.choose s := by
  simp [shortLayer]

theorem short_min_size (hm : 3 ≤ m) (hs : s ≤ m)
    (hw : 8*(m:ℝ)*Real.log (128*m) ≤ shorteningWeight m s H.card) :
    H.card/2 ≤ s ∧ 4 ≤ H.card/2 := by
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hl : 1 < Real.log (128*m) := (Real.lt_log_iff_exp_lt (by positivity)).mpr
    (by linarith [Real.exp_one_lt_three])
  have hmin : 8 < shorteningWeight m s H.card := by
    apply lt_of_lt_of_le _ hw
    nlinarith
  unfold shorteningWeight at hmin
  dsimp only at hmin
  split at hmin
  case isFalse => linarith
  rename_i ha
  refine ⟨ha,?_⟩
  obtain ⟨hc,hh⟩ := short_candidates (H := H) (u := fun _ => 0) ha
  have hz : balancedChoices H (H.card/2) (fun _ => 0) = H.powersetCard (H.card/2) := by
    simp [balancedChoices]
  have hle := Finset.card_le_card (show _ ⊆ shortLayer m s from fun A h => (hh A h).1)
  rw [hc,hz,Finset.card_powersetCard,short_layer_card] at hle
  have hle' : (H.card.choose (H.card/2):ℝ) * (m-H.card).choose (s-H.card/2) ≤ m.choose s :=
    by exact_mod_cast hle
  have hpos : (0:ℝ) < m.choose s := by exact_mod_cast Nat.choose_pos hs
  rw [lt_div_iff₀ hpos,mul_assoc] at hmin
  by_contra! hn
  have hpow : (2:ℝ)^(H.card/2) ≤ 8 := by
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show H.card/2 ≤ 3 by omega)).trans
      (by norm_num)
  exact hmin.not_ge (mul_le_mul hpow hle' (by positivity) (by norm_num))

theorem short_mass (hd : separated 5 D) {u : Fin m → ℝ} (hu : ∀ i, 0 ≤ u i)
    (ha : H.card/2 ≤ s) (hh : 4 ≤ H.card/2) (b : Word m) :
    2^(H.card/2) * H.card.choose (H.card/2) * (m-H.card).choose (s-H.card/2) ≤
      4 * ∑ v, (shortGood b H u s D v).card := by
  let R := (shortProduct H (H.card/2) s u).image (shortMap m)
  obtain ⟨hc,hr⟩ := short_candidates (H := H) (u := u) ha
  let f := fun A => freeWords (freeCube b (A ∩ H)) D
  have h1 (A) (hA : A ∈ R) : 2^(H.card/2) ≤ 2 * (f A).card := by
    have he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hr A hA).2).1).2
    exact he ▸ reserve_half hd b (by rwa [he] : 4 ≤ (A ∩ H).card)
  have h2 (v) : R.filter (fun A => v ∈ f A) ⊆ shortGood b H u s D v := by
    intro A hA
    obtain ⟨hA,hv⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_filter.mpr ⟨(hr A hA).1,(hr A hA).2,hv⟩
  have ht : ∑ A ∈ R, (f A).card ≤ ∑ v, (shortGood b H u s D v).card := by
    calc
      _ = ∑ A ∈ R, ∑ v : Word m, if v ∈ f A then 1 else 0 := by simp
      _ = ∑ v : Word m, (R.filter (fun A => v ∈ f A)).card := by rw [Finset.sum_comm]; simp
      _ ≤ _ := Finset.sum_le_sum fun v _ => Finset.card_le_card (h2 v)
  have he := Finset.sum_le_sum h1
  rw [Finset.sum_const,smul_eq_mul,← Finset.mul_sum] at he
  have h3 : H.card.choose (H.card/2) * (m-H.card).choose (s-H.card/2) ≤ 2 * R.card := by
    change R.card = _ at hc
    rw [hc,← mul_assoc]
    exact Nat.mul_le_mul_right _ (balanced_count hu (by omega))
  nlinarith [Nat.mul_le_mul_left (2^(H.card/2)) h3]

end NearCube
