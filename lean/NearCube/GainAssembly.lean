-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.Window
public import NearCube.EndpointRow
public import NearCube.EdgeFar
public import NearCube.FinishGain

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

theorem gain_assembly (P : Representatives K r) (pl : placed K z r)
    (hr : 2/3 ≤ r) (hr' : r < 1)
    {ξ T L : ℝ} (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1)
    (ht : (r-0.26)*T = (1-r)*(1-ξ)) (hl : L ≤ 2*r+r*T)
    (hD : ∀ w, P.total i w ≤ (1-r)*(1+ξ))
    {f : Coords n} (hf : f i = 1) (htf : 2*offNorm i f ≤ T)
    (hw : ∀ x ∈ K, ∀ y ∈ K, form f x - form f y ≤ L)
    (hs : ∀ w, P.tested i w →
      (1-r)*(0.069+0.59*ξ) < form f (P.pts w) - form f (P.pts (flipAt w i))
        + 1.5*P.margin i w - (1-(1-r)/2)*L) :
    ∃ (g : Euc n →ₗ[ℝ] ℝ) (b : ℝ), (∀ x ∈ K, |g x + b| ≤ 1) ∧
        ∀ w, r < signedVertex w i * (g (P.pts w) + b) := by
  have he : 0 < 1-r := sub_pos.mpr hr'
  have he' : 1-r ≤ 1/3 := by linarith
  have her : r + (1-r) = 1 := by ring
  have hu : 0 ≤ endpointBoost ξ := (gain_large hξ hξ').1.le
  have hout : K ⊆ Q n := pl.2.2.1
  have hp : ∀ w, P.pts w ∈ K := fun w => (P.fixed w).1
  suffices hrow : ∃ (g : Euc n →ₗ[ℝ] ℝ) (b : ℝ),
      (∀ x ∈ K, |g x + b| ≤ 1) ∧
      ∀ w, 1-(1-r) < signedVertex w i * (g (P.pts w) + b) by
    simpa only [sub_sub_cancel] using hrow
  refine normalize_row i pl.1 hout P.pts hp he he' hu (form f) hw ?_
  intro w hwpos v hvneg hagree
  have hflip : v = flipAt w i := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [flipAt, hwpos, hvneg]
    · rw [flipAt, Function.update_of_ne hji]
      exact (hagree j hji).symm
  have ha_eq : 1 - P.pts w i = P.dep i w := by
    change 1 - P.pts w i =
      1 - (if w i then (1 : ℝ) else -1) * P.pts w i
    simp [hwpos]
  have hb_eq : 1 + P.pts v i = P.dep i v := by
    change 1 + P.pts v i =
      1 - (if v i then (1 : ℝ) else -1) * P.pts v i
    simp [hvneg]
  simp only [ha_eq, hb_eq]
  subst v
  have ha : 0 ≤ P.dep i w :=
    (depth_in_cube hout (hp w) w i).1
  have hb : 0 ≤ P.dep i (flipAt w i) :=
    (depth_in_cube hout (hp (flipAt w i)) (flipAt w i) i).1
  rcases le_or_gt (P.margin i w) (0.15*(1-r)) with hnear | hfar
  · exact finish_gain hr her he hξ hξ' ha hb (hD w) hnear
      (hs w ⟨hwpos, hnear⟩)
  · right
    exact finish_far hr her he hξ hξ' ha hb hfar ht hl
      (far_width P hout hf hwpos htf hfar hr')

end NearCube
