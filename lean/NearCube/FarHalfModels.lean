-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FarHalfBodies
public import NearCube.FarHalfFace

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {K : Set (Euc n)} {G : Euc n ≃ᵃ[ℝ] Euc n}
  {z x y : Euc n} {μ : ℝ} {u : Coords n} {i j : Fin n}

theorem raised_east (hij : i ≠ j) :
    ∃ x y : Euc n, x ∈ raisedHalf i j ∧ y ∈ raisedHalf i j ∧ x ≠ y ∧ x i = 1 ∧ y i = 1 ∧
      segment ℝ x y ⊆ raisedHalf i j := by
  let x := EuclideanSpace.single i (1:ℝ)
  let y := raisedPoint i j
  have hx : x ∈ raisedHalf i j := (raised_band i j).cross_subset (half_axis_pos i)
  have hy : y ∈ raisedHalf i j := subset_convexHull ℝ _ (Or.inr (mem_singleton _))
  have hne : x ≠ y := by
    intro he
    have h := congrArg (fun z : Euc n => z j) he
    norm_num [x,y,raisedPoint,EuclideanSpace.single,Pi.single_apply,hij,hij.symm] at h
  exact ⟨x,y,hx,hy,hne,by simp [x],by simp [y,raisedPoint],(raised_body i j).convex.segment_subset hx hy⟩

theorem raised_west_singleton (i j : Fin n) :
    {x ∈ raisedHalf i j | x i = -1} = {-EuclideanSpace.single i (1:ℝ)} := by
  ext x
  constructor
  · rintro ⟨hx,he⟩
    rcases raised_west i j hx with ha|ha
    · linarith
    exact ha
  rw [mem_singleton_iff]
  rintro rfl
  exact ⟨(raised_band i j).cross_subset (half_axis_neg i),by simp⟩

theorem raised_asymmetric (hij : i ≠ j) : ¬ IsCentrallySymmetric (raisedHalf i j) := by
  rintro ⟨c,hc⟩
  obtain rfl := half_center_zero (raised_band i j) c hc
  obtain ⟨x,y,hx,hy,hne,hxi,hyi,_⟩ := raised_east hij
  have hr (z : Euc n) (hz : z ∈ raisedHalf i j) (hi : z i = 1) :
      -z = -EuclideanSpace.single i (1:ℝ) := by
    have h : -z ∈ raisedHalf i j := by simpa using (hc _).mp hz
    have hw : -z ∈ {x ∈ raisedHalf i j | x i = -1} := ⟨h,by simp [hi]⟩
    rwa [raised_west_singleton,mem_singleton_iff] at hw
  exact hne (neg_injective ((hr x hx hxi).trans (hr y hy hyi).symm))

end NearCube
