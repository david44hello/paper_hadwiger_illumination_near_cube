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

theorem slab_select (hb : 1/Real.sqrt 2 ≤ b) (hμ : b < μ)
    (hi : box 0 μ ⊆ M '' Q n) (ho : M '' box 0 b ⊆ Q n) :
    ∃ e : Equiv.Perm (Fin n), ∀ i,
      μ ≤ |M (EuclideanSpace.single i 1) (e i)| := by
  let v (i : Fin n) : Euc n := EuclideanSpace.single i 1
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hbig (i : Fin n) : ∃ j, μ ≤ |M (v i) j| := by
    by_contra! ht
    have he : ∀ᶠ t : ℝ in 𝓝[>] 1, ∀ j, |t * M (v i) j| < μ := by
      rw [Filter.eventually_all]
      intro j
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      apply (isOpen_lt (by fun_prop : Continuous fun t : ℝ => |t * M (v i) j|)
        continuous_const).mem_nhds
      simpa using ht j
    obtain ⟨t,ht',ht1⟩ := (he.and self_mem_nhdsWithin).exists
    change 1 < t at ht1
    have hmi : M (t • v i) ∈ box 0 μ := by
      rw [map_smul]
      intro j
      change |t * M (v i) j - 0| ≤ μ
      simpa using (ht' j).le
    obtain ⟨x,hx,hx'⟩ := hi hmi
    have hv := hx i
    rw [M.injective hx'] at hv
    change |t * (Pi.single i (1:ℝ) : Coords n) i - 0| ≤ 1 at hv
    rw [Pi.single_eq_same,mul_one,sub_zero] at hv
    linarith [le_abs_self t]
  choose e he using hbig
  let c (i : Fin n) := if 0 ≤ M (v i) (e i) then b else -b
  have hc (i : Fin n) : |c i| = b := by
    unfold c; split <;> simp [abs_of_pos hb']
  have ht (i : Fin n) : b * μ ≤ c i * M (v i) (e i) := by
    have hh := mul_le_mul_of_nonneg_left (he i) hb'.le
    unfold c; split
    · next h => rwa [abs_of_nonneg h] at hh
    · next h => rw [abs_of_neg (not_le.mp h)] at hh; linarith
  have hinj : Function.Injective e := by
    intro i j hij
    by_contra hn
    have hm : c i • v i + c j • v j ∈ box 0 b := by
      intro l
      change |c i * (Pi.single i (1:ℝ) : Coords n) l +
        c j * (Pi.single j (1:ℝ) : Coords n) l - 0| ≤ b
      by_cases hli : l = i
      · subst l; simp [hn,hc]
      by_cases hlj : l = j
      · subst l; simp [hli,hc]
      simp [hli,hlj,hb'.le]
    have hu := ho (Set.mem_image_of_mem M hm) (e j)
    rw [map_add,map_smul,map_smul] at hu
    change |c i * M (v i) (e j) + c j * M (v j) (e j) - 0| ≤ 1 at hu
    have hti := ht i
    rw [hij] at hti
    have hsq : 1 ≤ 2*b*b := by
      have hs : (1/Real.sqrt 2)^2 = (1:ℝ)/2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num),one_pow]
      nlinarith [mul_self_le_mul_self (show (0:ℝ) ≤ 1/Real.sqrt 2 by positivity) hb]
    nlinarith [(abs_le.mp hu).2,ht j,mul_lt_mul_of_pos_left hμ hb']
  exact ⟨Equiv.ofBijective e ⟨hinj,Finite.surjective_of_injective hinj⟩,he⟩

end NearCube
