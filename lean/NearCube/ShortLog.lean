-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ShortData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

open Real

theorem short_log {m h s : ℕ} (ha : h/2 < s) (hb : s-h/2 < m-h) (hc : s < m) :
    0 < shorteningWeight m s h ∧
    log (shorteningWeight m s h) = (↑(h/2:ℕ))*log 2 + log (h.choose (h/2)) +
      log ((m-h).choose (s-h/2)) - log (m.choose s) := by
  have h1 : 0 < h.choose (h/2) := Nat.choose_pos (by omega)
  have h2 : 0 < (m-h).choose (s-h/2) := Nat.choose_pos hb.le
  have h3 : 0 < m.choose s := Nat.choose_pos hc.le
  simp only [shorteningWeight,if_pos ha.le]
  constructor
  · positivity
  simp (disch := positivity) only [log_div,log_mul,log_pow]

theorem short_log_upper {m h s : ℕ} (hm : 0 < m) (hw : 0 < shorteningWeight m s h)
    (hu : shorteningWeight m s h < 8 * (m:ℝ) * log (128*m)) :
    log (shorteningWeight m s h) ≤ log 1024 + 2 * log m := by
  have hl := log_le_sub_one_of_pos (show (0:ℝ) < 128*m by positivity)
  have h0 : (0:ℝ) ≤ m := by positivity
  have ht : shorteningWeight m s h ≤ 1024 * (m:ℝ)^2 := by
    nlinarith only [hu,h0,mul_le_mul_of_nonneg_left hl h0]
  have hU := log_le_log hw ht
  simpa only [log_mul (by norm_num : (1024:ℝ) ≠ 0) (by positivity : (m:ℝ)^2 ≠ 0),
    log_pow,Nat.cast_ofNat] using hU

end NearCube
