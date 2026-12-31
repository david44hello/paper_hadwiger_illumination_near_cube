-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ShortGrowth

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

open Real

variable {m k s h n j l : ℕ → ℕ} {r x u v b d : ℝ}

theorem atScale.comp {f : ℕ → ℕ} (hu : atScale k m u) (hf : Tendsto f atTop atTop) :
    atScale (k ∘ f) (m ∘ f) u :=
  Tendsto.comp hu hf

theorem scale_double (hk : Tendsto k atTop atTop) : atScale k (fun i => 2*k i) 2 := by
  unfold atScale
  refine (tendsto_const_nhds (x := (2:ℝ))).congr' ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with i hi
  push_cast
  rw [mul_div_cancel_right₀ _ (by positivity)]

theorem scale_floor (hk : Tendsto k atTop atTop) (hb : 0 < b) :
    atScale k (fun i => ⌊b * k i⌋₊) b :=
  (tendsto_nat_floor_mul_div_atTop hb.le).comp (tendsto_natCast_atTop_atTop.comp hk)

theorem limit_window (hk : Tendsto k atTop atTop)
    (hm : atScale k m r) (hs : atScale k s b)
    (hb : 1/2 < b) (hb' : b < r-2) (hp : 0 < shortExponent r b 1)
    (hbad : ∀ i, ¬ shorteningCondition (m i) (k i) (s i)) : False := by
  let q := fun i => m i - 2*k i - s i
  have hq : atScale k q (r-2-b) := (hm.sub (scale_double hk) (by linarith)).sub hs hb'
  have hg := (hq.grows hk (by linarith)).eventually (eventually_ge_atTop 2)
  have hex (i : ℕ) : ∃ h, h ≤ k i ∧ (2 ≤ q i → q i ≤ h ∧
      shorteningWeight (m i) (s i) h < 8*(m i:ℝ)*log (128*m i)) := by
    by_cases hi : 2 ≤ q i
    · have he := hbad i
      unfold shorteningCondition at he
      push Not at he
      obtain ⟨h,hl,hu,hw⟩ := he hi
      exact ⟨h,hu,fun _ => ⟨hl,hw⟩⟩
    exact ⟨0,Nat.zero_le _,fun he => (hi he).elim⟩
  choose h hh hfail using hex
  have hmem (i : ℕ) : (h i : ℝ) / k i ∈ Icc (0:ℝ) 1 := by
    refine ⟨by positivity,?_⟩
    by_cases hi : k i = 0
    · simp [hi]
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hh i
  obtain ⟨x,hx,f,hf,hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  have hf' := hf.tendsto_atTop
  have hhx : atScale (k ∘ f) (h ∘ f) x := hlim
  have hlow : r-2-b ≤ x := by
    apply le_of_tendsto_of_tendsto (hq.comp hf') hhx
    filter_upwards [hf'.eventually hg] with i hi
    exact div_le_div_of_nonneg_right (by exact_mod_cast (hfail (f i) hi).1) (by positivity)
  have hw := weight_eventually (hk.comp hf') (hm.comp hf') (hs.comp hf') hhx
    hb hb' hp (by linarith) hx.2
  obtain ⟨i,h1,h2⟩ := (hw.and (hf'.eventually hg)).exists
  exact (hfail (f i) h2).2.not_ge h1

end NearCube
