-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ThreeData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {d : ℕ} {K : Set (Prism d)} {B : Set (Euc d)}
  {w : Word 3} {i j : Triple} {s t : ℝ} {a : Coords 3}
  {z : Prism d} {u : Euc d} {x : Euc 3} {f : Prism d →ₗ[ℝ] ℝ}

theorem touching_edge (h : faceHyp 1 B K) (w : Word 3) {b : Euc d}
    (hb : b ∈ B) (hi : j ≠ i) : ∃ y : Euc 3, (b,y) ∈ K ∧
    (∀ l, l ≠ i → y l = cubeCorner w l) ∧
    cornerPlane w j y = fromCorner w y i ∧ fromCorner w y i ≤ 1 := by
  have hF := all_slices h b hb
  obtain ⟨y,hy,he⟩ := hF.2.2.2 {i} (by simp) w
  have hy' := hF.2.2.1 hy i
  have he' (l : Triple) (hl : l ≠ i) := he l (by simpa using hl)
  have hh (l : Triple) (hl : l ≠ i) : fromCorner w y l = 0 := by
    simp only [fromCorner, he' l hl]
    cases hw : w l <;> simp [cubeCorner,hw]
  refine ⟨y,hy,he',?_,?_⟩
  · rw [cornerPlane,hh _ hi,add_zero, Finset.sum_eq_single i]
    · exact fun l _ hl => hh l hl
    · simp
  · unfold fromCorner
    split <;> linarith [hy'.1,hy'.2]

theorem three_force (h : faceHyp 1 B K) (he : exceptional K w j)
    (hb : z.1 ∈ B) (hi : j ≠ i) : (z.1, cubeCorner (flipAt w i)) ∈ K := by
  obtain ⟨y,hy,hc,hp,hu⟩ := touching_edge h w hb hi
  have hd : fromCorner w y i = 1 := hu.antisymm (hp ▸ he _ hy)
  have hq : y = cubeCorner (flipAt w i) := by
    ext l
    by_cases hl : l = i
    · subst l
      cases hw : w i <;> simp [cubeCorner,fromCorner,flipAt,hw] at hd ⊢ <;> linarith
    · rw [hc l hl]
      simp [cubeCorner,flipAt,hl]
  rwa [← hq]

theorem three_neighbor (w : Word 3) (i : Triple) (a : Coords 3) :
    coordEval a w (cubeCorner (flipAt w i)) = a i := by
  rw [coordEval, Finset.sum_eq_single i]
  · cases hw : w i <;> simp [fromCorner,cubeCorner,flipAt,hw]
  · intro l _ hl
    cases hw : w l <;> simp [fromCorner,cubeCorner,flipAt,hl,hw]
  · simp

end NearCube
