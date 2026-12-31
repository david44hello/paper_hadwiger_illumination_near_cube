-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ShortEstimate
public import NearCube.ShortExponent
public import NearCube.ShortLog

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

open Real

variable {m k s h n j l : ℕ → ℕ} {r x u v b d : ℝ}

theorem atScale.smaller (hu : atScale k j u) (hv : atScale k n v) (hlt : u < v) :
    ∀ᶠ i in atTop, j i < n i := by
  unfold atScale at hu hv
  filter_upwards [hu.eventually_lt hv hlt] with i hi
  by_contra! he
  exact hi.not_ge (div_le_div_of_nonneg_right (by exact_mod_cast he) (by positivity))

theorem weight_growth (hk : Tendsto k atTop atTop)
    (hm : atScale k m r) (hs : atScale k s b) (hh : atScale k h x)
    (hb : 1/2 < b) (hb' : b < r-2) (hx : 0 < x) (hx' : x ≤ 1) :
    (∀ᶠ i in atTop, 0 < shorteningWeight (m i) (s i) (h i)) ∧
    Tendsto (fun i => log (shorteningWeight (m i) (s i) (h i)) / (k i:ℝ)) atTop
      (𝓝 (shortExponent r b x)) := by
  have ha := hh.half hk
  have hsa := hs.sub ha (by linarith)
  have hmh := hm.sub hh (by linarith)
  have hg := (ha.smaller hs (by linarith)).and
    ((hsa.smaller hmh (by linarith)).and (hs.smaller hm (by linarith)))
  constructor
  · filter_upwards [hg] with i hi
    exact (short_log hi.1 hi.2.1 hi.2.2).1
  have h1 := hh.choose ha hk (by linarith) (by linarith)
  have h2 := hmh.choose hsa hk (by linarith) (by linarith)
  have h3 := hm.choose hs hk (by linarith) (by linarith)
  have ht := (((Tendsto.mul_const (log 2) ha).add h1).add h2).sub h3
  rw [joint_middle hx,show r-x-(b-x/2) = r-b-x/2 by ring,
    show x/2*log 2 + x*log 2 = 3*x/2*log 2 by ring] at ht
  refine ht.congr' ?_
  filter_upwards [hg] with i hi
  rw [(short_log hi.1 hi.2.1 hi.2.2).2]
  ring

theorem weight_eventually (hk : Tendsto k atTop atTop)
    (hm : atScale k m r) (hs : atScale k s b) (hh : atScale k h x)
    (hb : 1/2 < b) (hb' : b < r-2) (hp : 0 < shortExponent r b 1)
    (hx : 0 < x) (hx' : x ≤ 1) :
    ∀ᶠ i in atTop, 8 * (m i:ℝ) * log (128*m i) ≤ shorteningWeight (m i) (s i) (h i) := by
  obtain ⟨hw,ht⟩ := weight_growth hk hm hs hh hb hb' hx hx'
  have hr : 0 < r := by linarith
  have hc : Tendsto (fun i => (k i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have h0 := (hc.inv_tendsto_atTop.const_mul (log 1024)).add
    ((hm.log_zero hk hr).const_mul 2)
  rw [mul_zero,mul_zero,add_zero] at h0
  filter_upwards [hw,h0.eventually_lt ht (exponent_lower hb hb' hp hx hx'),
    (hm.grows hk hr).eventually (eventually_gt_atTop 0)] with i hw' hu hm'
  by_contra! he
  apply hu.not_ge
  simp only [Pi.inv_apply]
  apply le_trans (div_le_div_of_nonneg_right (short_log_upper hm' hw' he) (by positivity : (0:ℝ) ≤ k i))
  exact le_of_eq (by ring)

end NearCube
