-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

theorem mesh_abs (y : Mesh N) : |meshValue y| = meshLevel y := by
  rw [meshValue,abs_mul,mesh_sign_abs,one_mul,abs_of_nonneg (by unfold meshLevel; positivity)]

theorem cell_abs (v : Mesh N) : |cellValue v| = cellLevel v := by
  rw [cellValue,abs_mul,mesh_sign_abs,one_mul,abs_of_nonneg (by unfold cellLevel; split <;> positivity)]

theorem mesh_level_mem (hN : 0 < N) (y : Mesh N) : meshLevel y ∈ Icc (0:ℝ) 1 := by
  unfold meshLevel
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast Nat.le_of_lt_succ y.2.isLt

theorem cell_level_mem (hN : 0 < N) (v : Mesh N) : cellLevel v ∈ Ioc (0:ℝ) 1 := by
  unfold cellLevel
  split
  · exact ⟨zero_lt_one,le_rfl⟩
  rename_i h
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast (show v.2.val + 1 ≤ N by omega)

theorem cell_same (he : y.1 = v.1) :
    cellError y v = |meshLevel y - cellLevel v| := by
  rw [cellError,meshValue,cellValue,he,← mul_sub,abs_mul,mesh_sign_abs,one_mul]

theorem cell_opp (he : y.1 ≠ v.1) :
    cellError y v = meshLevel y + cellLevel v := by
  have h : meshSign v.1 = -meshSign y.1 := by
    cases h1 : y.1 <;> cases h2 : v.1 <;> simp [meshSign,h1,h2] at he ⊢
  rw [cellError,meshValue,cellValue,h,neg_mul,sub_neg_eq_add,← mul_add,
    abs_mul,mesh_sign_abs,one_mul]
  rw [abs_of_nonneg (by unfold meshLevel cellLevel; split <;> positivity)]

theorem mesh_atom (hN : 0 < N) (h : meshAllows y v) (hv : v.2.val = N) :
    cellError y v = ((N-y.2.val:ℕ):ℝ)/N := by
  have he := Or.resolve_right h (by omega)
  rw [cell_same he,cellLevel,ite_eq_left hv,abs_of_nonpos
    (sub_nonpos.mpr (mesh_level_mem hN _).2),meshLevel,Nat.cast_sub (by omega)]
  field_simp
  ring

theorem mesh_cell (hN : 0 < N) (hv : v.2.val ≠ N) :
    (meshIndex y v:ℝ)/N ≤ cellError y v ∧
      cellError y v ≤ ((meshIndex y v:ℝ)+1)/N := by
  have hN' : 0 < (N:ℝ) := by positivity
  by_cases he : y.1 = v.1
  · rw [cell_same he,meshIndex,ite_eq_left he,cellLevel,ite_eq_right hv,meshLevel,← sub_div,
      abs_div,abs_of_pos hN']
    split
    · rename_i hi
      have ht : (v.2.val:ℝ)+1 ≤ y.2.val := by exact_mod_cast hi
      rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,abs_of_nonneg (by linarith)]
      constructor <;> gcongr <;> linarith
    rename_i hi
    have ht : (y.2.val:ℝ) ≤ v.2.val := by exact_mod_cast (Nat.le_of_not_lt hi)
    rw [Nat.cast_sub (by omega),abs_of_nonpos (by linarith)]
    constructor <;> gcongr <;> linarith
  rw [cell_opp he,meshIndex,ite_eq_right he,cellLevel,ite_eq_right hv,meshLevel,
    Nat.cast_add,← add_div]
  constructor <;> apply div_le_div_of_nonneg_right _ hN'.le <;> linarith

theorem mesh_error_le (hN : 0 < N) (h : meshAllows y v) : cellError y v ≤ 1 := by
  by_cases he : y.1 = v.1
  · rw [cell_same he,abs_le]
    obtain ⟨h1,h2⟩ := mesh_level_mem hN y
    obtain ⟨h3,h4⟩ := cell_level_mem hN v
    constructor <;> linarith
  have hl := Or.resolve_left h he
  rw [cell_opp he,cellLevel,ite_eq_right (by omega),meshLevel,← add_div,
    div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (show y.2.val+(v.2.val+1) ≤ N by omega)

end NearCube
