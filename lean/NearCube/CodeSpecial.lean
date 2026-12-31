-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeUniform

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m h a q k : ℕ} {S U : Finset (Word m)} {F : Set (Euc m)}
  {G : Finset (Word m) → Prop}

theorem family_all (hm : 3 ≤ m) : CodingFamily (allMissing m) (2^(m-1)) := by
  have hp : 2^m = 2 * (2:ℕ)^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have he : codeCount m (2^m) = allMissing m := by
    funext S
    apply propext
    change S.card = 2^m ↔ S = Finset.univ
    rw [← Finset.card_eq_iff_eq_univ]
    simp [Word]
  have h := family_count hm (le_refl (2^m))
  rwa [he,show (2^m+1)/2 = (2:ℕ)^(m-1) by omega] at h

theorem family_one (hm : 3 ≤ m) : CodingFamily (oneMissing m) (2^(m-1)) := by
  obtain ⟨F,hF,h1,h2⟩ := (family_parity hm true).exampleBody
  refine ⟨le_refl _,?_,F,hF,⟨true,h1⟩,h2⟩
  rintro S ⟨c,hc⟩
  exact (family_parity hm c).independent S hc

theorem full_power (hm : 3 ≤ m) (hg : CodingFamily G (2^(m-1))) (hk : m = 2^k) :
    edgeMaximum G = 2^(m-1) + 2^(m-1)/m ∧ m ∣ (2:ℕ)^(m-1) := by
  have hp : 2^m = 2 * (2:ℕ)^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have he := edge_exact hm hg (Or.inl ⟨k,hk⟩)
  have hc := (power_code (show m-1+1 = 2^k by omega)).1
  rw [Nat.sub_add_cancel (by omega),mul_comm] at hc
  exact ⟨by omega,_,hc.symm⟩

theorem full_grows (hm : 7 ≤ m) : m*m ≤ (2:ℕ)^(m-1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn hi =>
    rw [show n+1-1 = n-1+1 by omega,pow_succ]
    nlinarith

theorem full_uniform (kp : kabatianskyPanchenko) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (G : Finset (Word m) → Prop), CodingFamily G (2^(m-1)) →
      |(edgeMaximum G:ℝ) - (2:ℝ)^(m-1) - (2:ℝ)^(m-1)/m| ≤ ε * ((2:ℝ)^(m-1)/m) := by
  obtain ⟨b,hb⟩ := exists_nat_gt (1/(ε/2))
  filter_upwards [edge_uniform kp (half_pos he),eventually_ge_atTop (b+7)] with m hw hm
  intro G hG
  let N := (2:ℕ)^(m-1)
  have hm' : 0 < m := by omega
  have hmR : (0:ℝ) < m := by exact_mod_cast hm'
  have hp : (2:ℝ)^m = 2*(2:ℝ)^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel hm']
  have hN : (N:ℝ) = (2:ℝ)^(m-1) := by simp [N]
  have hu : |edgeCorrection G N - ((N/m:ℕ):ℝ)| ≤ ε/2 * ((N/m:ℕ):ℝ) := hw _ _ hG
  rw [edgeCorrection,hp,← hN,abs_le] at hu
  have h1 : ((N/m:ℕ):ℝ) ≤ (N:ℝ)/m := (le_div_iff₀ hmR).mpr
    (by exact_mod_cast Nat.div_mul_le_self N m)
  have h2 : (N:ℝ)/m < ((N/m:ℕ):ℝ)+1 := (div_lt_iff₀ hmR).mpr
    (by rw [mul_comm]; exact_mod_cast Nat.lt_mul_div_succ N hm')
  have hb' : (b:ℝ) ≤ ((N/m:ℕ):ℝ) := by
    exact_mod_cast (show b ≤ m by omega).trans
      ((Nat.le_div_iff_mul_le hm').mpr (full_grows (by omega : 7 ≤ m)))
  have h3 := (div_le_iff₀ (half_pos he)).mp (hb.le.trans hb')
  rw [← hN,abs_le]
  constructor <;> nlinarith [hu.1,hu.2,mul_le_mul_of_nonneg_left h1 he.le]

end NearCube
