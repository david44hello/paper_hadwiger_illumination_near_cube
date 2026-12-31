-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshSampler

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

def samplerSize (N m : ℕ) (L : ℝ) := ∑ V : Fin m → Mesh N, sampler L V

def sampleLaw (L : ℝ) (V : Fin m → Mesh N) := sampler L V / samplerSize N m L

theorem sampler_size_pos (hN : 0 < N) (L : ℝ) (m : ℕ) : 0 < samplerSize N m L := by
  unfold samplerSize sampler
  rw [Finset.sum_comm,Finset.sum_congr rfl (fun (j : ℕ) _ => base_mass_total hN
    (by positivity : 0 ≤ (j:ℝ)/m) m)]
  simp
  positivity

theorem sample_nonneg (L : ℝ) (V : Fin m → Mesh N) : 0 ≤ sampleLaw L V :=
  div_nonneg (sampler_nonneg _ _) (Finset.sum_nonneg (fun _ _ => sampler_nonneg _ _))

theorem sample_total (hN : 0 < N) (L : ℝ) (m : ℕ) :
    ∑ V : Fin m → Mesh N, sampleLaw L V = 1 := by
  unfold sampleLaw
  rw [← Finset.sum_div]
  exact div_self (sampler_size_pos hN L m).ne'

theorem sample_bound (hm : 0 < m) (hN : 0 < N) (ht : 0 ≤ t) (hu : t ≤ L)
    (V : Fin m → Mesh N) :
    baseMass t V ≤ Real.exp 1 * ((L+2)*m) * sampleLaw L V := by
  have hl := sampler_bound hm ht hu V
  have h1 : samplerSize N m L ≤ (L+2)*m := sampler_total hm hN (ht.trans hu)
  calc
    _ ≤ Real.exp 1 * sampler L V := hl
    _ = Real.exp 1 * samplerSize N m L * sampleLaw L V := by
      have hp := sampler_size_pos hN L m
      rw [sampleLaw,mul_assoc,mul_div_cancel₀ _ hp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le)
      (sample_nonneg _ _)

end NearCube
