-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.HalfData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

private lemma interior_thickHalf_of_sum_lt {u v : Euc n}
    (hv : v ∈ box (0 : Euc n) (1/2))
    (hd : (∑ l, |u l - v l|) < 0.29) :
    u ∈ interior (thickHalf n 0.29) := by
  have hsum (t : Finset (Fin n)) :
      Continuous (fun z : Euc n => ∑ l ∈ t, |z l - v l|) := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | @insert l t hl ih =>
      simp only [Finset.sum_insert hl]
      let p : Euc n →ₗ[ℝ] ℝ :=
        { toFun := fun z => z l
          map_add' := by
            intro a b
            rfl
          map_smul' := by
            intro a b
            rfl }
      have hp : Continuous (fun z : Euc n => z l) :=
        p.continuous_of_finiteDimensional
      have hc : Continuous (fun _ : Euc n => v l) := continuous_const
      exact (hp.sub hc).abs.add ih
  let S : Set (Euc n) := {z | (∑ l, |z l - v l|) < 0.29}
  have hopen : IsOpen S := by
    exact isOpen_lt (hsum Finset.univ) continuous_const
  have hsub : S ⊆ thickHalf n 0.29 := by
    intro z hz
    change (∑ l, |z l - v l|) < 0.29 at hz
    exact ⟨v, hv, hz.le⟩
  exact interior_maximal hsub hopen hd

private lemma signedVertex_coord_cases (w : Word n) (l : Fin n) :
    signedVertex w l = 1 ∨ signedVertex w l = -1 := by
  have h : signedVertex w l = (if w l then (1 : ℝ) else -1) := rfl
  rw [h]
  split <;> simp

private lemma trial_step_interior {w : Word n} {z : Euc n}
    (i j : Fin n)
    (hj : reflectAt w z j = 1/2)
    (hz : ∀ l, 1/2 ≤ reflectAt w z l ∧ reflectAt w z l < 3/2) :
    ∃ R : ℝ, 0 < R ∧
      z + R • inward w (trial i j) ∈ interior (thickHalf n 0.29) := by
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n))
      (reflectAt w z) ⟨j, Finset.mem_univ j⟩
  have hk1 : reflectAt w z k - 1/2 < 1 := by
    linarith only [(hz k).2]
  obtain ⟨R, hR, hR1⟩ := exists_between hk1
  have hR0 : 0 < R := by
    linarith only [hR, (hz k).1]
  let u : Euc n := z + R • inward w (trial i j)
  have habs (l : Fin n) : |signedVertex w l| = 1 := by
    rcases signedVertex_coord_cases w l with h | h <;> rw [h] <;> norm_num
  have hu (l : Fin n) :
      u l = signedVertex w l * (reflectAt w z l - R * trial i j l) := by
    change z l + R * (-(signedVertex w l * trial i j l)) =
      signedVertex w l * (signedVertex w l * z l - R * trial i j l)
    rcases signedVertex_coord_cases w l with h | h <;> rw [h] <;> ring
  let v : Euc n :=
    WithLp.toLp 2 (fun l => if l = j then signedVertex w l * (1/2) else u l)
  have hv (l : Fin n) :
      v l = if l = j then signedVertex w l * (1/2) else u l := rfl
  have hvbox : v ∈ box (0 : Euc n) (1/2) := by
    intro l
    change |v l - (0 : ℝ)| ≤ 1/2
    rw [sub_zero, hv l]
    by_cases hlj : l = j
    · rw [if_pos hlj, abs_mul, habs l, one_mul]
      norm_num
    · rw [if_neg hlj, hu l, abs_mul, habs l, one_mul]
      have ht : trial i j l = 1 := by
        simp [trial, hlj]
      rw [ht, mul_one, abs_le]
      constructor
      · linarith only [(hz l).1, hR1]
      · have hle : reflectAt w z l ≤ reflectAt w z k :=
          hk l (Finset.mem_univ l)
        linarith only [hR, hle]
  have hd : (∑ l, |u l - v l|) < 0.29 := by
    rw [Finset.sum_eq_single j]
    · rw [hv j, if_pos rfl, hu j, ← mul_sub, abs_mul, habs j, one_mul, hj]
      have ht : trial i j j = if j = i then (-0.246 : ℝ) else -0.29 := by
        simp [trial]
      rw [ht]
      split <;> rw [abs_lt] <;> constructor <;> norm_num <;>
        linarith only [hR0, hR1]
    · intro l _ hlj
      rw [hv l, if_neg hlj, sub_self, abs_zero]
    · intro hj'
      exact (hj' (Finset.mem_univ j)).elim
  exact ⟨R, hR0, interior_thickHalf_of_sum_lt hvbox hd⟩

private lemma interior_mixing {K : Set (Euc n)} (hc : Convex ℝ K)
    {u y : Euc n} (hu : u ∈ interior K) (hy : y ∈ K)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    (1-s) • u + s • y ∈ interior K := by
  have ha : 0 < 1 - s := sub_pos.mpr hs'
  let f : Euc n → Euc n := fun z => (1-s)⁻¹ • (z - s • y)
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hsub : f ⁻¹' interior K ⊆ K := by
    intro z hz
    have hz' : f z ∈ K := interior_subset hz
    have h := hc hz' hy ha.le hs.le (sub_add_cancel (1 : ℝ) s)
    change (1-s) • ((1-s)⁻¹ • (z - s • y)) + s • y ∈ K at h
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul, sub_add_cancel] at h
    exact h
  apply interior_maximal hsub (isOpen_interior.preimage hf)
  change (1-s)⁻¹ • ((1-s) • u + s • y - s • y) ∈ interior K
  rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  exact hu

theorem enter_by_mixing {K : Set (Euc n)} (hK : IsConvexBody K)
    (hin : thickHalf n 0.29 ⊆ K) {w : Word n} {x y : Euc n}
    (hx : x ∈ frontier K) (hy : y ∈ K) {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (i j : Fin n)
    (he : reflectAt w x j - s * reflectAt w y j = (1-s)/2)
    (hb : ∀ l, (1-s)/2 ≤ reflectAt w x l - s * reflectAt w y l ∧
        reflectAt w x l - s * reflectAt w y l < 3*(1-s)/2) :
    Illuminates K (inward w (trial i j)) x := by
  have ha : 0 < 1 - s := sub_pos.mpr hs'
  let z : Euc n := (1-s)⁻¹ • (x - s • y)
  have hz (l : Fin n) :
      reflectAt w z l =
        (reflectAt w x l - s * reflectAt w y l) / (1-s) := by
    change signedVertex w l * ((1-s)⁻¹ * (x l - s * y l)) =
      (signedVertex w l * x l - s * (signedVertex w l * y l)) / (1-s)
    rw [div_eq_mul_inv]
    ring
  have hj : reflectAt w z j = 1/2 := by
    rw [hz j, div_eq_iff ha.ne']
    linarith only [he]
  have hbz (l : Fin n) :
      1/2 ≤ reflectAt w z l ∧ reflectAt w z l < 3/2 := by
    rw [hz l]
    constructor
    · apply (le_div_iff₀ ha).2
      linarith only [(hb l).1]
    · apply (div_lt_iff₀ ha).2
      linarith only [(hb l).2]
  obtain ⟨R, hR, hu⟩ := trial_step_interior i j hj hbz
  have huK : z + R • inward w (trial i j) ∈ interior K :=
    interior_mono hin hu
  have hmix := interior_mixing hK.convex huK hy hs hs'
  have hstep : x + ((1-s)*R) • inward w (trial i j) ∈ interior K := by
    change (1-s) • ((1-s)⁻¹ • (x - s • y) +
      R • inward w (trial i j)) + s • y ∈ interior K at hmix
    rw [smul_add, smul_smul, mul_inv_cancel₀ ha.ne', one_smul,
      smul_smul, add_right_comm, sub_add_cancel] at hmix
    exact hmix
  refine ⟨?_, (1-s)*R, mul_pos ha hR, hstep⟩
  intro hzero
  rw [hzero, smul_zero, add_zero] at hstep
  rw [hK.frontier_eq_sdiff] at hx
  exact hx.2 hstep

end NearCube
