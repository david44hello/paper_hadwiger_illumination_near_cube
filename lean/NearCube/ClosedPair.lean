-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ClosedCombination

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {F : Set (Euc m)} {x z : Euc m} {v u c : Word m}
  {i j : Fin m} {a : Coords m} {δ : ℝ}

theorem closed_agrees (hs : ∑ j, edgeGap v z j < 1) : trialAgrees v z := by
  intro i
  have hi := lt_of_le_of_lt (Finset.single_le_sum (f := edgeGap v z)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i)) hs
  cases h : v i <;> simp [h] <;> intro he <;> simp [h,edgeGap,cubeCorner,he] at hi

theorem two_absent_edge (hF : F ∈ faceFamily m 1) (hv : cubeCorner v ∉ F)
    (hu : cubeCorner (flipAt v i) ∉ F) : ∃ x ∈ F, edgePoint v i x := by
  obtain ⟨x,hx,hg⟩ := closed_edge hF v i
  have h1 : x i ≠ cubeCorner v i := by
    intro he
    have h : x = cubeCorner v := by ext j; by_cases hj : j = i; rwa [hj]; exact hg j hj
    exact hv (h ▸ hx)
  have h2 : x i ≠ cubeCorner (flipAt v i) i := by
    intro he
    have h : x = cubeCorner (flipAt v i) := by
      ext j
      by_cases hj : j = i
      · rwa [hj]
      simp [hg j hj,cubeCorner,flipAt,hj]
    exact hu (h ▸ hx)
  obtain ⟨h0,h3⟩ := hF.2.2.1 hx i
  refine ⟨x,hx,?_,hg⟩
  cases h : v i <;> simp [cubeCorner,h,flipAt] at h1 h2 <;> constructor <;> exact lt_of_le_of_ne
    (by assumption) (by first | assumption | exact Ne.symm (by assumption))

theorem closed_pair (hF : F ∈ faceFamily m 1) (hz : z ∈ F.extremePoints ℝ)
    (hne : ∀ u, z ≠ cubeCorner u) (hv : hasPreference F z v) (hu : hasPreference F z u)
    (hvu : v ≠ u) : ∃ i, u = flipAt v i ∧ edgePoint v i z := by
  have ho := hF.2.2.1
  have hZ := ho hz.1
  obtain ⟨i,rfl⟩ := open_pair hZ (closed_gap_strict hF hz hne hv)
    (closed_gap_strict hF hz hne hu) hvu
  obtain ⟨x,hx,hc⟩ := two_absent_edge hF (closed_absent ho hv) (closed_absent ho hu)
  obtain ⟨a,ha,hl,hp⟩ := hv
  obtain ⟨b,hb,hl',hp'⟩ := hu
  have he : z = x := by
    apply open_pin (a := a) (b := b) hZ (ho hx) hc
      (fun j => hl.trans_le (closed_loss hF ha hp hl j).1)
      (fun j => hl'.trans_le (closed_loss hF hb hp' hl' j).1)
    · rw [← preferred_loss hZ hp]
      exact open_loss_bound ho ha hp hx hc
    rw [← preferred_loss hZ hp']
    exact open_loss_bound ho hb hp' hx (edge_point_flip hc)
  exact ⟨i,rfl,he.symm ▸ hc⟩

end NearCube
