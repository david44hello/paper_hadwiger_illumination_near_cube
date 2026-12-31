-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SlabData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {w : Coords n} {S : SlabSigns n} {b μ p : ℝ}
  {M : Euc n ≃ₗ[ℝ] Euc n} {D : Fin n → Four → ℝ}

theorem slab_scaling (ho : M '' slabs w S b ⊆ Q n)
    (x : Euc n) (c : ℝ) (hc : 0 ≤ c)
    (hx : ∀ j, |x j| ≤ c) (ht : ∀ a, |form (slabRow w S a) x| ≤ b*c) :
    ∀ j, |M x j| ≤ c := by
  intro j
  rcases hc.eq_or_lt with hz | hp
  · have he : x = 0 := by
      ext i
      exact abs_eq_zero.mp ((hx i).antisymm (by rw [← hz]; exact abs_nonneg _)
        |>.trans hz.symm)
    rw [he,map_zero]
    simpa using hc
  have hi : c⁻¹ • x ∈ slabs w S b := by
    constructor
    · intro i
      change |c⁻¹ * x i - 0| ≤ 1
      rw [sub_zero,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
      exact hx i
    · intro a
      rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),
        inv_mul_le_iff₀ hp,mul_comm c]
      exact ht a
  have h := ho (mem_image_of_mem M hi) j
  rw [map_smul] at h
  change |c⁻¹ * M x j - 0| ≤ 1 at h
  rwa [sub_zero,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one] at h

private theorem unit_eval (i : Fin n) (v : Coords n) :
    form v (EuclideanSpace.single i 1) = v i := by
  rw [form_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj,Ne.symm hj]
  · simp

theorem slab_step_bound (hw : lightWeights w) (hs : balancedSlabs w S)
    (hb : 0.7071 ≤ b) (ho : M '' slabs w S b ⊆ Q n)
    (q : Four → ℝ) {y : ℝ} (hy : spread q y) (i j : Fin n)
    (hm : 0.7071 ≤ |M (EuclideanSpace.single i 1) j|)
    (hg : ∀ l, |testVector S D q l| ≤ mass4 q + 0.445*y)
    (hd : |testVector S D q i| ≤ mass4 q - 0.445*y)
    (ht : ∀ a, |form (slabRow w S a) (testVector S D q)| ≤ 0.705 * mass4 q + 0.75*y) :
    M (testVector S D q) j ≤ mass4 q := by
  let v := EuclideanSpace.single i (1:ℝ)
  let e : ℝ := if 0 ≤ M v j then 1 else -1
  have he : |e| = 1 := by unfold e; split <;> norm_num
  have he' : e * M v j = |M v j| := by
    unfold e; split
    · next hp => rw [one_mul,abs_of_nonneg hp]
    · next hn => rw [neg_one_mul,abs_of_neg (not_le.mp hn)]
  let a := 1.51*y*e
  let c := mass4 q + 0.7071*1.51*y
  let g := testVector S D q
  have hy' := hy.1
  have hm' : 0 ≤ mass4 q := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc : 0 ≤ c := by unfold c; positivity
  have ha : |a| = 1.51*y := by
    unfold a
    rw [abs_mul,he,mul_one,abs_of_nonneg (by positivity)]
  have hx (l : Fin n) : |(g + a • v) l| ≤ c := by
    change |g l + a * (Pi.single i (1:ℝ) : Coords n) l| ≤ c
    by_cases hli : l = i
    · subst l
      rw [Pi.single_eq_same,mul_one]
      apply (abs_add_le _ _).trans
      unfold c g; linarith
    · rw [Pi.single_eq_of_ne hli,mul_zero,add_zero]
      unfold c g; linarith [hg l]
  have ht' (l : Four) : |form (slabRow w S l) (g + a • v)| ≤ b*c := by
    rw [map_add,map_smul,smul_eq_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,ha,show v = EuclideanSpace.single i (1:ℝ) from rfl,unit_eval,slabRow,
      abs_mul,hs.1,mul_one,abs_of_nonneg (hw.1 i)]
    have h1 := mul_le_mul_of_nonneg_right hb hc
    have h2 := mul_le_mul_of_nonneg_left (hw.2.2 i) (show 0 ≤ 1.51*y by positivity)
    unfold c at h1 ⊢
    unfold g; linarith [ht l]
  have hh := (le_abs_self _).trans (slab_scaling ho _ c hc hx ht' j)
  rw [map_add,map_smul] at hh
  change M g j + 1.51*y*e*M v j ≤ c at hh
  rw [mul_assoc (1.51*y),he'] at hh
  unfold c g at hh
  change 0.7071 ≤ |M v j| at hm
  linarith [mul_le_mul_of_nonneg_right hm hy']

end NearCube
