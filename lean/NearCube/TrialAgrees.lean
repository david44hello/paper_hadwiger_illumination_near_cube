-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TrialStrict

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ}

theorem trial_agrees {F : Set (Euc m)} {z d : Euc m} (hF : F ⊆ unitCube m)
    (hd : Illuminates F d z) :
    trialAgrees (trialWord d) z ∧
    (∀ i, z i = 0 ∨ z i = 1 → 0 < |d i|) := by
  have hs (i : Fin m) (s : ℝ) (hne : s ≠ 0) (hb : ∀ y ∈ F, s*y i ≤ s*z i) :
      s*d i < 0 := by
    let a : Coords m := Pi.single i s
    have ha : a ≠ 0 := by
      intro he
      have he' := congrFun he i
      simpa [a,hne] using he'
    have he (x : Euc m) : form a x = s*x i := by
      simp [form_apply,a,Pi.single_apply,ite_mul]
    have hh := trial_strict ha (fun y hy => by rw [he,he]; exact hb y hy) hd
    rwa [he] at hh
  have h0 (i : Fin m) (hi : z i = 0) : 0 < d i := by
    have h1 := hs i (-1) (by norm_num) (fun y hy => by linarith [(hF hy i).1])
    linarith
  have h1 (i : Fin m) (hi : z i = 1) : d i < 0 := by
    have h2 := hs i 1 (by norm_num) (fun y hy => by linarith [(hF hy i).2])
    linarith
  constructor
  · intro i
    exact ⟨fun hi => decide_eq_false (h0 i hi).not_gt,fun hi => decide_eq_true (h1 i hi)⟩
  · intro i hi
    apply abs_pos.mpr
    exact hi.elim (fun hi => (h0 i hi).ne') (fun hi => (h1 i hi).ne)

end NearCube
