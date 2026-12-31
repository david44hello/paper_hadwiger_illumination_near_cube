-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)}
  {x z : Euc m} {v u : Word m} {i j : Fin m} {A : Finset (Word m)}

theorem open_slice_region (hK : Convex ℝ K) {c : Euc m}
    (hc : ∀ p ∈ unitCube n, (p,c) ∈ K) :
    IsOpen {a : ↥(unitCube n) × Euc m | a.2 ∈ interior (sliceAt K a.1.val)} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨p,y⟩ hy
  change y ∈ interior (sliceAt K p.val) at hy
  let f := fun (t : ℝ) (u : Euc m) => (1-t)⁻¹ • (u - t • c)
  have hcont : ContinuousAt (fun t => f t y) 0 := by
    unfold f
    fun_prop (disch := norm_num)
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, f t y ∈ interior (sliceAt K p.val) :=
    hcont.preimage_mem_nhds (isOpen_interior.mem_nhds (by simpa [f] using hy))
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))
  obtain ⟨t,⟨ht,ht'⟩,hy'⟩ := (hsmall.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  let U := (f t) ⁻¹' interior (sliceAt K p.val)
  have hU : IsOpen U := isOpen_interior.preimage (by unfold f; fun_prop)
  have hUp : ∀ᶠ a : ↥(unitCube n) × Euc m in 𝓝 (p,y), a.2 ∈ U :=
    (hU.preimage continuous_snd).mem_nhds hy'
  have he (i : Fin n) : ∀ᶠ a : ↥(unitCube n) × Euc m in 𝓝 (p,y),
      (1-t)*p.val i ≤ a.1.val i ∧ a.1.val i ≤ (1-t)*p.val i+t := by
    have hi : Continuous (fun a : ↥(unitCube n) × Euc m => a.1.val i) := by fun_prop
    apply Eventually.and
    · rcases (p.property i).1.eq_or_lt with hh | hh
      · exact Eventually.of_forall fun a => by rw [← hh,mul_zero]; exact (a.1.property i).1
      exact (hi.continuousAt.eventually (lt_mem_nhds
        (show (1-t)*p.val i < p.val i by nlinarith))).mono fun _ h => le_of_lt h
    · rcases (p.property i).2.eq_or_lt with hh | hh
      · exact Eventually.of_forall fun a => by
          rw [hh,mul_one,sub_add_cancel]; exact (a.1.property i).2
      exact (hi.continuousAt.eventually (gt_mem_nhds
        (show p.val i < (1-t)*p.val i+t by nlinarith))).mono fun _ h => le_of_lt h
  filter_upwards [Filter.eventually_all.mpr he,hUp] with a ha hay
  let q := t⁻¹ • (a.1.val - (1-t) • p.val)
  have hq : q ∈ unitCube n := by
    intro i
    change t⁻¹ * (a.1.val i - (1-t)*p.val i) ∈ Set.Icc (0:ℝ) 1
    rw [← div_eq_inv_mul]
    exact ⟨div_nonneg (sub_nonneg.mpr (ha i).1) ht.le,
      (div_le_iff₀ ht).mpr (by linarith [(ha i).2])⟩
  refine mem_interior.mpr ⟨U,?_,hU,hay⟩
  intro u hu
  have hu' : f t u ∈ sliceAt K p.val := interior_subset hu
  have hmem : (p.val,f t u) ∈ K := hu'
  have hl := hK hmem (hc q hq) (sub_pos.mpr ht').le ht.le (sub_add_cancel 1 t)
  change ((1-t) • p.val + t • q,(1-t) • f t u + t • c) ∈ K at hl
  unfold q f at hl
  rw [smul_inv_smul₀ ht.ne',add_sub_cancel,smul_inv_smul₀ (sub_pos.mpr ht').ne',
    sub_add_cancel] at hl
  exact hl

end NearCube
