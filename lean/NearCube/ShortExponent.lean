-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ShortSupport

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

open Real

variable {m k s h n j l : ℕ → ℕ} {r x u v b d : ℝ}

def shortExponent (r b x : ℝ) :=
  3*x/2*log 2 + jointEntropy (b-x/2) (r-b-x/2) - jointEntropy b (r-b)

theorem exponent_margin (hr : 5/2 < r) (hpos : 0 < shortThreshold r) :
    ∃ b, 1/2 < b ∧ b < r-2 ∧ 0 < shortExponent r b 1 := by
  have hc : Continuous (fun t => shortExponent r t 1) := by
    unfold shortExponent jointEntropy
    fun_prop
  have h1 : 0 < shortExponent r (r-2) 1 := by
    simpa only [shortExponent,mul_one,show r-2-1/2 = r-5/2 by ring,
       show r-(r-2) = 2 by ring,show (2:ℝ)-1/2 = 3/2 by ring,shortThreshold] using hpos
  have hp : ∀ᶠ t in 𝓝[<] (r-2), 0 < shortExponent r t 1 :=
    (hc.continuousAt.continuousWithinAt).eventually (lt_mem_nhds h1)
  have ht : ∀ᶠ t in 𝓝[<] (r-2), 1/2 < t :=
    (lt_mem_nhds (show 1/2 < r-2 by linarith) : ∀ᶠ t in 𝓝 (r-2), 1/2 < t).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨b,hb,hp',hlt⟩ := (ht.and (hp.and self_mem_nhdsWithin)).exists
  exact ⟨b,hb,hlt,hp'⟩

theorem exponent_lower (hb : 1/2 < b) (hb' : b < r-2)
    (hp : 0 < shortExponent r b 1) (hx : 0 < x) (hx' : x ≤ 1) :
    0 < shortExponent r b x := by
  have ht := joint_segment hb (show 1/2 < r-b by linarith) hx.le hx'
  have h0 := mul_pos hx hp
  unfold shortExponent at h0 ⊢
  linarith only [ht,h0]

theorem joint_middle (hx : 0 < x) : jointEntropy (x/2) (x-x/2) = x * log 2 := by
  rw [show x-x/2 = x/2 by ring,jointEntropy,show x/2+x/2 = x by ring,
    log_div hx.ne' (by norm_num)]
  ring

end NearCube
