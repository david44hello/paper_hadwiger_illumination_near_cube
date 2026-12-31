-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LocalLight

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {w v : Word n} {i j : Fin n} {x y p : Euc n}
  {r a A h δ γ η C q β B g : ℝ}

theorem box_free (hK : IsConvexBody K) (ho : K ⊆ Q n) (hl : boxLights K r)
    (hr : r = 1/Real.sqrt 2) (hx : x ∈ frontier K) (hn : orthant (flipAt w i) x)
    (hout : ∀ j, j ≠ i → depth (flipAt w i) x j ≤ 0.415) :
    Illuminates K (otherEndLight w i 0.228) x := by
  apply hl w x hx _ 1.29 (by norm_num)
  intro j
  have hb := hn j
  have hu := (abs_le.mp (reflected_bound (flipAt w i) (ho (hK.frontier_subset hx)) j)).2
  have hr' : 0.7071 < r := hr ▸ root_interval.1
  by_cases he : j = i
  · subst j
    have he : reflectAt (flipAt w i) x i = -reflectAt w x i := by
      unfold reflectAt signedVertex flipAt
      cases hw : w i <;> simp [hw]
    simp only [singleTest, ite_true, abs_lt]
    constructor <;> linarith
  · have he' : reflectAt (flipAt w i) x j = reflectAt w x j := by
      simp [reflectAt,signedVertex,flipAt,he]
    have hd := hout j he
    unfold depth at hd
    simp only [singleTest, ite_eq_right he,abs_lt]
    constructor <;> linarith

end NearCube
