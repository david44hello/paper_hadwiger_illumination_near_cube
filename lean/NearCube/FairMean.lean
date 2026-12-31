-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshBias
public import NearCube.MeshGain

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {p q : Bool} {r l : ℝ}

def cellMean (t : ℝ) (y : Mesh N) := ∑ v, fairTilt t y v * cellError y v

def totalMean (t : ℝ) (Y : Fin m → Mesh N) := ∑ i, cellMean t (Y i)

theorem cell_mean_mem (hN : 0 < N) (ht : 0 ≤ t) (y : Mesh N) :
    cellMean t y ∈ Icc (0:ℝ) 1 := by
  refine ⟨Finset.sum_nonneg (fun v _ => mul_nonneg (fair_tilt_nonneg ht _ _) (abs_nonneg _)),?_⟩
  refine le_trans ?_ (fair_tilt_sum hN ht y).le
  refine Finset.sum_le_sum fun v _ => ?_
  rcases (fair_tilt_nonneg ht y v).eq_or_lt with h|h
  · rw [← h,zero_mul]
  exact mul_le_of_le_one_right h.le (fair_error hN (fair_allows h))

theorem single_mean_lower (hN : 0 < N) (ht : 0 ≤ t) (y : Mesh N) :
    1 - meshLevel y - 2*t ≤ ∑ v, meshTilt t y v * cellError y v := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun v => meshTilt t y v * cellError y v)
    (fun v _ => mul_nonneg (mesh_tilt_nonneg ht _ _) (abs_nonneg _))
    (Finset.mem_univ (meshAtom y)))
  rw [atom_cost hN]
  obtain ⟨hu,hv⟩ := mesh_level_mem hN y
  nlinarith [mul_le_mul_of_nonneg_right (atom_mass hN ht y) (sub_nonneg.mpr hv)]

theorem cell_mean_lower (hN : 0 < N) (ht : 0 ≤ t) (y : Mesh N) :
    1 - meshLevel y - 2*t ≤ cellMean t y := by
  have ha := single_mean_lower hN ht y
  by_cases hy : y.2.val = 0
  · have hb := single_mean_lower hN ht (meshReverse y)
    have he (v : Mesh N) : cellError (meshReverse y) v = cellError y v :=
      (zero_cell (y := meshReverse y) hy v).trans (zero_cell hy v).symm
    simp only [he,show meshLevel (meshReverse y) = meshLevel y by rfl] at hb
    simp only [cellMean,fairTilt,hy,ite_true,div_mul_eq_mul_div,add_mul,
      ← Finset.sum_div,Finset.sum_add_distrib]
    linarith
  simpa only [cellMean,fairTilt,ite_eq_right hy] using ha

theorem total_mean_lower (hN : 0 < N) (ht : 0 ≤ t) (Y : Fin m → Mesh N) :
    signCost Y - m*(2*t) ≤ totalMean t Y := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => cell_mean_lower hN ht (Y i)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh

theorem total_mean_continuous (Y : Fin m → Mesh N) :
    ContinuousOn (fun t => totalMean t Y) (Ici 0) := by
  exact continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun v _ => (fair_continuous (Y i) v).mul continuousOn_const

end NearCube
