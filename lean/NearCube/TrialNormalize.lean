-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TrialPass
public import NearCube.TrialWeight

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ}

theorem trial_normalize {V : Finset (Euc m)} (hk : 1 ≤ k) (hm : 2*k < m)
    (hv : V.card ≤ 2^m) (h : passes k V) :
    ∃ D : Word m → Coords m, trialWeights D ∧ trialHits D k := by
  obtain ⟨f,hw,hp,hf⟩ := direction_labels (by omega) hv h
  let S := fun v => ∑ i, |f v i|
  have hs (v : Word m) : 0 < S v := by
    haveI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
    exact Finset.sum_pos (fun i _ => hp v i) Finset.univ_nonempty
  let D := fun v i => |f v i| / S v
  have hD : trialWeights D := by
    refine ⟨fun v i => div_pos (hp v i) (hs v),fun v => ?_⟩
    unfold D
    rw [← Finset.sum_div]
    exact div_self (hs v).ne'
  refine ⟨D,hD,?_⟩
  intro H hH w t ht
  obtain ⟨d,hd,h1,_,h2⟩ := h H hH w t ht
  let v := trialWord d
  refine ⟨v,h1,fun c hc => ?_⟩
  have he : ∀ i ∉ H, v i = w i :=
    fun i hi => agrees_on h1 (by simp [trialPoint,hi])
  have ha : trialBound H t (fun i => trialSign v i * c i) := by
    intro i hi x hx
    obtain ⟨h0,hc'⟩ := hc i hi
    unfold trialSign
    cases hh : v i <;> simp only [hh, Bool.false_eq_true, ite_false, ite_true] at hc' ⊢
    · linarith [mul_le_mul_of_nonneg_left hx.2 h0]
    · linarith [mul_nonneg h0 hx.1]
  have had (i) : trialSign v i * d i = |d i| := by
    unfold trialSign v trialWord
    by_cases hi : d i < 0
    · simp [hi,abs_of_neg hi]
    · simp [hi,abs_of_nonneg (not_lt.mp hi)]
  have hh := trial_weight v w had he (h2 _ ha)
  have hd' : f v = d := hf d hd
  unfold D
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div,div_lt_iff₀ (hs v),one_mul]
  unfold S
  rw [hd']
  exact hh

end NearCube
