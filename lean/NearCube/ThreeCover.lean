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

private lemma edge_coord (w : Word 3) (i : Triple) (s : ℝ) (j : Triple) :
    edgeAt w i s j = (if w j then (1:ℝ) else 0) +
      (if j = i then s * (if w j then (-1:ℝ) else 1) else 0) := by
  have hd : diagonal w j = if w j then (-1:ℝ) else 1 := by
    have h : diagonal w j = -(if w j then (1:ℝ) else -1) := rfl
    rw [h]
    by_cases hw : w j = true
    · rw [if_pos hw, if_pos hw]
    · rw [if_neg hw, if_neg hw, neg_neg]
  have hc : cubeCorner w j = if w j then (1:ℝ) else 0 := rfl
  have he : edgeAt w i s j =
      cubeCorner w j + (if j = i then s * diagonal w j else 0) := rfl
  rw [he, hc, hd]

private lemma edge_true {w : Word 3} {i : Triple} {s : ℝ} (h : w i = true) :
    edgeAt w i s i = 1 - s := by
  rw [edge_coord, if_pos h, if_pos (rfl : i = i), if_pos h]
  ring

private lemma edge_false {w : Word 3} {i : Triple} {s : ℝ} (h : ¬ w i = true) :
    edgeAt w i s i = s := by
  rw [edge_coord, if_neg h, if_pos (rfl : i = i), if_neg h]
  ring

private lemma edge_off {w : Word 3} {i j : Triple} {s : ℝ} (hj : j ≠ i) :
    edgeAt w i s j = if w j then (1:ℝ) else 0 := by
  rw [edge_coord, if_neg hj, add_zero]

private lemma edge_point {y : Euc 3} (hy : y ∈ unitCube 3) (i : Triple)
    (he : ∀ j, j ≠ i → y j = 0 ∨ y j = 1) :
    ∃ (w : Word 3) (s : ℝ), s ∈ Set.Icc (0:ℝ) (1/2) ∧ y = edgeAt w i s := by
  have hy' : ∀ j, y j ∈ Set.Icc (0:ℝ) 1 := hy
  obtain ⟨h0, h1⟩ := hy' i
  obtain ⟨w, hw⟩ : ∃ w : Word 3, ∀ j, w j = true ↔ 1/2 < y j :=
    ⟨fun j => decide (1/2 < y j), fun j => by simp⟩
  refine ⟨w, min (y i) (1 - y i), ⟨?_, ?_⟩, ?_⟩
  · exact le_min h0 (by linarith)
  · rcases le_total (y i) (1/2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  · ext j
    by_cases hj : j = i
    · rw [hj]
      by_cases h2 : 1/2 < y i
      · have h3 : w i = true := (hw i).mpr h2
        have h4 : min (y i) (1 - y i) = 1 - y i := min_eq_right (by linarith)
        rw [edge_true h3, h4]
        ring
      · have h3 : ¬ w i = true := fun h => h2 ((hw i).mp h)
        have h4 : min (y i) (1 - y i) = y i := min_eq_left (by linarith)
        rw [edge_false h3, h4]
    · rw [edge_off hj]
      rcases he j hj with h2 | h2
      · have h3 : ¬ w j = true := fun h => by
          have h5 := (hw j).mp h
          linarith
        rw [if_neg h3, h2]
      · have h3 : w j = true := (hw j).mpr (by linarith)
        rw [if_pos h3, h2]

theorem three_cover (h : faceHyp 1 B K) (hz : z ∈ frontier K) :
    ∃ w, z ∈ edgeCell K w := by
  have hK : IsConvexBody K := h.2.1
  have hzK : z ∈ K := hK.frontier_subset hz
  have hzB : z.1 ∈ B := (Set.mem_prod.mp (h.2.2.1 hzK)).1
  have hF : sliceAt K z.1 ∈ faceFamily 3 1 := all_slices h z.1 hzB
  have hsub : sliceAt K z.1 ⊆ unitCube 3 := hF.2.2.1
  have hzF : z.2 ∈ sliceAt K z.1 := by
    change (z.1, z.2) ∈ K
    exact hzK
  obtain ⟨H, t, x, y, hH, ht0, ht1, hx, hy, hzxy, he⟩ :=
    face_decomp (by norm_num : 1 < 3) hsub
      (fun H hH y hy => fill_projection hF H hH y hy) hzF
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hH
  have he' : ∀ j, j ≠ i → y j = 0 ∨ y j = 1 :=
    fun j hj => he j (by simpa using hj)
  obtain ⟨w, s, hs, hyw⟩ := edge_point hy i he'
  have hxK : (z.1, x) ∈ K := hx
  have hform : z.2 = t • x + (1-t) • edgeAt w i s := by
    rw [← hyw]
    exact hzxy
  have hc : ∃ (i : Triple) (s t : ℝ) (x : Euc 3),
      s ∈ Icc (0:ℝ) (1/2) ∧ t ∈ Icc (0:ℝ) (1/2) ∧ (z.1,x) ∈ K ∧
      z.2 = t • x + (1-t) • edgeAt w i s :=
    ⟨i, s, t, x, hs, ⟨ht0, ht1⟩, hxK, hform⟩
  exact ⟨w, hz, hc⟩

theorem flip_edge_mid (w : Word 3) (i : Triple) : edgeAt (flipAt w i) i (1/2) = edgeAt w i (1/2) := by
  ext j
  by_cases hj : j = i
  · rw [hj]
    have hf : flipAt w i i = !w i := by simp [flipAt]
    by_cases h : w i = true
    · have h' : ¬ flipAt w i i = true := by simp [hf, h]
      rw [edge_false h', edge_true h]
      norm_num
    · have h' : flipAt w i i = true := by simpa [hf] using h
      rw [edge_true h', edge_false h]
      norm_num
  · have hf : flipAt w i j = w j := by
      first
        | exact Function.update_of_ne hj _ _
        | simp [flipAt, hj]
    rw [edge_off hj, edge_off hj, hf]

end NearCube
