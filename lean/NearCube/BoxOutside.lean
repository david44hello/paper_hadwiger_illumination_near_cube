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

theorem box_outside (hK : IsConvexBody K) (ho : K ⊆ Q n) (hl : boxLights K r)
    (hr : r = 1/Real.sqrt 2) (hx : x ∈ frontier K) (hn : orthant w x)
    (ht : blocksTest K w x i j A h) (hh : 0 < h) (hu : h ≤ 1)
    (ha : 0 ≤ A) (ha' : A ≤ 0.18) :
    depth w x j ≤ 1-r+h*max (1-r) ((1-r-depth w x i)/(1-A)) := by
  let c := max (1-r) ((1-r-depth w x i)/(1-A))
  have hr1 : 0.7071 < r := hr ▸ root_interval.1
  have hr2 : r < 0.7072 := hr ▸ root_interval.2
  have hc : 1-r ≤ c := le_max_left _ _
  have hA : 0 < 1-A := by linarith
  have hci : (1-r-depth w x i)/(1-A) ≤ c := le_max_right _ _
  have hcr : c < r := by
    apply max_lt (by linarith)
    rw [div_lt_iff₀ hA]
    have hp := mul_le_mul_of_nonneg_left ha' (show 0 ≤ r by linarith)
    linarith only [hp,hr1,(depth_in_cube ho (hK.frontier_subset hx) w i).1]
  by_contra! hbad
  have hj : c < (depth w x j - 1 + r)/h := by
    rw [lt_div_iff₀ hh]
    change 1-r+h*c < depth w x j at hbad
    linarith
  obtain ⟨t,htc,ht'⟩ := exists_between (lt_min hcr hj)
  obtain ⟨htr,hj'⟩ := lt_min_iff.mp ht'
  have ht0 : 0 < t := by linarith
  apply ht
  refine hl w x hx _ t ht0 ?_
  intro l
  rw [abs_lt]
  have h0 := hn l
  have h1 := (abs_le.mp (reflected_bound w (ho (hK.frontier_subset hx)) l)).2
  by_cases hlj : l = j
  · subst l
    rw [lt_div_iff₀ hh] at hj'
    unfold depth at hj'
    simp only [singleTest,eq_self,ite_true]
    constructor <;> nlinarith
  by_cases hli : l = i
  · subst l
    have hti := (div_lt_iff₀ hA).mp (hci.trans_lt htc)
    unfold depth at hti
    simp only [singleTest, ite_eq_right hlj, eq_self, ite_true]
    constructor <;> nlinarith
  simp only [singleTest, ite_eq_right hlj, ite_eq_right hli]
  constructor <;> linarith

end NearCube
