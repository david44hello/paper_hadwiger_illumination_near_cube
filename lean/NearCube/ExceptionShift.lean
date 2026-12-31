-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ExceptionRoute
public import NearCube.TransitionClear

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

variable {x : Euc n} {b : ℕ} {δ : ℝ}

def clearRay (c : Word n) (j : Fin n) := cubeCorner (flipAt c j) - cubeCorner c

theorem clear_ray_ne (c : Word n) (j : Fin n) : clearRay c j ≠ 0 :=
  sub_ne_zero.mpr (fun he => flip_distinct c j (cubeCorner_injective n he))

theorem clear_corner (c : Word n) (j : Fin n) :
    cubeCorner c + clearRay c j = cubeCorner (flipAt c j) := by
  unfold clearRay
  abel

theorem clear_square (c : Word n) (hne : i ≠ j) :
    cubeCorner (flipAt c i) + clearRay c j = cubeCorner (flipAt (flipAt c i) j) := by
  ext l
  change cubeCorner (flipAt c i) l + (cubeCorner (flipAt c j) l - cubeCorner c l) = _
  by_cases h : l = j
  · subst l
    simp [cubeCorner,flipAt,hne.symm]
  simp [cubeCorner,flipAt,h] <;> rfl

theorem zone_segment (hx : x ∈ unitCube n) (hne : x ≠ cubeCorner (flipAt c i))
    (h : ∀ l, l ≠ i → x l = cubeCorner c l) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ x = t • cubeCorner c + (1-t) • cubeCorner (flipAt c i) := by
  let t := if c i then x i else 1-x i
  have ht : t ∈ Icc (0:ℝ) 1 := by
    unfold t
    split <;> constructor <;> linarith [(hx i).1,(hx i).2]
  have he : x = t • cubeCorner c + (1-t) • cubeCorner (flipAt c i) := by
    ext l
    change x l = t * cubeCorner c l + (1-t) * cubeCorner (flipAt c i) l
    by_cases hl : l = i
    · subst l
      cases hh : c i <;> simp [t,cubeCorner,flipAt,hh]
    rw [h l hl,show cubeCorner (flipAt c i) l = cubeCorner c l by simp [cubeCorner,flipAt,hl]]
    ring
  exact ⟨t,lt_of_le_of_ne ht.1 (fun hz => hne (by simpa [← hz] using he)),ht.2,he⟩

theorem ray_test (ho : K ⊆ unitCube n) (hs : B ⊆ absent K) (hj : clearAt c B (absent K) j)
    (hz : x ∈ exceptionZone c B) {f : Euc n →ₗ[ℝ] ℝ} (hf : IsOutwardNormal K x f) :
    f (clearRay c j) ≤ 0 ∧ (f (clearRay c j) = 0 → f (cubeCorner c) = f x) := by
  have h1 : cubeCorner c + clearRay c j ∈ K := by
    rw [clear_corner]
    by_contra hh
    exact hj.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
  have hu := hf.2.2 _ h1
  rw [map_add] at hu
  rcases hz with hz|⟨i,hi,hx⟩
  · rw [hz] at hu ⊢
    exact ⟨by linarith,fun _ => rfl⟩
  have hne : i ≠ j := by rintro rfl; exact hj.1 (hs hi)
  have h2 : cubeCorner (flipAt c i) + clearRay c j ∈ K := by
    rw [clear_square c hne]
    by_contra hh
    exact hj.2 i hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
  have hv := hf.2.2 _ h2
  rw [map_add] at hv
  have hn : x ≠ cubeCorner (flipAt c i) :=
    fun he => (Finset.mem_filter.mp (hs hi)).2 (he ▸ hf.1)
  obtain ⟨t,ht,ht',he⟩ := zone_segment (ho hf.1) hn hx
  have hl := congrArg f he
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hl
  have ha := mul_le_mul_of_nonneg_left hu ht.le
  have hb := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ht')
  refine ⟨by linarith,fun hz => ?_⟩
  apply le_antisymm (by linarith)
  apply le_of_mul_le_mul_left _ ht
  rw [hz] at hb
  linarith

end NearCube
