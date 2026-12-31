-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshRound
public import NearCube.MeshProduct
public import NearCube.RateDirection

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

def upperMesh (x : Euc m) (Y : Fin m → Mesh N) : Prop :=
  ∀ i, x i = meshSign (Y i).1 * |x i| ∧
    |x i| ≤ meshLevel (Y i) ∧ meshLevel (Y i) ≤ |x i| + 1/N

theorem round_mesh (hN : 0 < N) (hx : x ∈ Q m) : ∃ Y : Fin m → Mesh N, upperMesh x Y := by
  have hu (i) : |x i| ≤ 1 := by simpa using hx i
  choose Y hy h1 h2 using fun i => round_above hN (abs_nonneg _) (hu i) (decide (0 ≤ x i))
  refine ⟨Y,fun i => ⟨?_,h1 i,h2 i⟩⟩
  rw [hy,mesh_orientation]

theorem mesh_round_close (h : upperMesh x Y) (i : Fin m) :
    |x i - meshValue (Y i)| ≤ 1/N := by
  obtain ⟨h1,h2,h3⟩ := h i
  unfold meshValue
  rw [h1]
  rw [← mul_sub,abs_mul,mesh_sign_abs,one_mul,abs_of_nonpos (sub_nonpos.mpr h2)]
  linarith

theorem point_step (hN : 0 < N) (h : meshAllows y v) (ha : 0 ≤ a)
    (hu : a ≤ meshLevel y) (ht : 0 < t) (ht' : t < 1) :
    |meshSign y.1 * a - t * cellValue v| < 1 := by
  obtain ⟨hp,hv⟩ := cell_level_mem hN v
  have h1 := (mesh_level_mem hN y).2
  have h2 := mul_lt_mul_of_pos_right ht' hp
  have h3 := mul_pos ht hp
  rw [cellValue,mul_left_comm t,abs_lt]
  by_cases he : y.1 = v.1
  · rw [he]
    cases hh : v.1 <;> simp [meshSign] <;> constructor <;> linarith
  have h4 := mesh_error_le hN h
  rw [cell_opp he] at h4
  have hh : meshSign v.1 = -meshSign y.1 := by
    cases h1 : y.1 <;> cases h2 : v.1 <;> simp [meshSign,h1,h2] at he ⊢
  rw [hh]
  cases h' : y.1 <;> simp [meshSign] <;> constructor <;> linarith

theorem cost_step (hN : 0 < N) (h : upperMesh x Y) (V : Fin m → Mesh N) (i : Fin m) :
    |x i - (1-1/(N:ℝ))*cellValue (V i)| ≤ cellError (Y i) (V i) + 2*(1/N) := by
  have h1 := mesh_round_close h i
  have h2 : |(1/(N:ℝ))*cellValue (V i)| ≤ 1/N := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/N),cell_abs]
    exact mul_le_of_le_one_right (by positivity) (cell_level_mem hN _).2
  have h3 := abs_sub_le (x i) (meshValue (Y i)) (cellValue (V i))
  rw [show x i - (1-1/(N:ℝ))*cellValue (V i) =
    (x i - cellValue (V i)) + (1/N)*cellValue (V i) by ring]
  apply (abs_add_le _ _).trans
  unfold cellError
  linarith

end NearCube
