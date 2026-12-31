-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshProduct

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

def sampler (L : ℝ) (V : Fin m → Mesh N) : ℝ :=
  ∑ j ∈ Finset.range (⌈L*m⌉₊+1), baseMass ((j:ℝ)/m) V

theorem sampler_nonneg (L : ℝ) (V : Fin m → Mesh N) : 0 ≤ sampler L V :=
  Finset.sum_nonneg fun _ _ => base_mass_nonneg (by positivity) _

theorem sampler_total (hm : 0 < m) (hN : 0 < N) (hL : 0 ≤ L) :
    ∑ V : Fin m → Mesh N, sampler L V ≤ (L+2)*m := by
  unfold sampler
  rw [Finset.sum_comm,Finset.sum_congr rfl (fun (j : ℕ) _ => base_mass_total hN
    (by positivity : 0 ≤ (j:ℝ)/m) m)]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ L*m),show (1:ℝ) ≤ m by exact_mod_cast hm]

theorem base_larger (ht : 0 ≤ t) (ht' : t ≤ b) (hb : b ≤ t + a) (v : Mesh N) :
    meshBase t v ≤ Real.exp a * meshBase b v := by
  have ha : 0 ≤ a := by linarith
  have hu : 0 ≤ b := ht.trans ht'
  have he : 2 * (1+b) ≤ Real.exp a * (2*(1+t)) := by
    nlinarith [Real.add_one_le_exp a]
  have hl : rawBase t v ≤ rawBase b v := by
    unfold rawBase
    split
    · exact le_rfl
    exact div_le_div_of_nonneg_right ht' (by positivity)
  have hp : 0 ≤ rawBase b v := by unfold rawBase; split <;> positivity
  rw [meshBase,meshBase,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans
    ((mul_le_mul_of_nonneg_left he hp).trans_eq (by ring))

theorem sampler_bound (hm : 0 < m) (ht : 0 ≤ t) (hu : t ≤ L) (V : Fin m → Mesh N) :
    baseMass t V ≤ Real.exp 1 * sampler L V := by
  let j := ⌈t*m⌉₊
  have hp : 0 < (m:ℝ) := by positivity
  have hj : j ∈ Finset.range (⌈L*m⌉₊+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_mono (mul_le_mul_of_nonneg_right hu hp.le)))
  have h1 : t ≤ (j:ℝ)/m := (le_div_iff₀ hp).mpr (Nat.le_ceil _)
  have h2 : (j:ℝ)/m ≤ t + 1/m := by
    rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ t*m)).le
  have hh := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => mesh_base_nonneg ht (V i))
    (fun i _ => base_larger ht h1 h2 (V i))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Real.exp_natCast_mul,show (m:ℝ) * (1/m) = 1 by field_simp] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j : ℕ => baseMass ((j:ℝ)/m) V)
      (fun j _ => base_mass_nonneg (by positivity) _) hj) (Real.exp_pos 1).le)

end NearCube
