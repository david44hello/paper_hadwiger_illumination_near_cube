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

theorem box_exclude (hK : IsConvexBody K) (ho : K ⊆ Q n) (hl : boxLights K r)
    (hr : r = 1/Real.sqrt 2) (hh : boxParams r A h)
    (hx : x ∈ frontier K) (hj : j ≠ i) (hn : orthant (flipAt v j) x)
    (ht : blocksTest K v x i j A h)
    (hd : ∀ l, l ≠ i → l ≠ j → ¬ Illuminates K (diagonal (flipAt (flipAt v j) l)) x) :
    False := by
  have hr1 : 0.7071 < r := hr ▸ root_interval.1
  have hr2 : r < 0.7072 := hr ▸ root_interval.2
  have hxr (l : Fin n) := abs_le.mp (reflected_bound v (ho (hK.frontier_subset hx)) l)
  have hpos (l : Fin n) (hl : l ≠ j) : 0 ≤ reflectAt v x l := by
    simpa [reflectAt,signedVertex,flipAt,hl] using hn l
  have hneg : reflectAt v x j ≤ 0 := by
    have h' := hn j
    have he : reflectAt (flipAt v j) x j = - reflectAt v x j := by
      unfold reflectAt signedVertex flipAt
      cases hw : v j <;> simp [hw]
    linarith
  apply ht
  rcases hh with ⟨rfl,hlo,hhi⟩|⟨rfl,rfl⟩
  · have hmul : r*(2*r-1) = 1-r := by
      have e : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
      rw [hr]
      field_simp
      nlinarith
    have hh0 : 0 < h := by linarith
    have hc : (1-r)/h < r := (div_lt_iff₀ hh0).mpr (by nlinarith)
    obtain ⟨t,ht,htr⟩ := exists_between hc
    have ht0 : 0 < t := (div_pos (by linarith) hh0).trans ht
    rw [div_lt_iff₀ hh0] at ht
    refine hl v x hx _ t ht0 ?_
    intro l
    obtain ⟨h1,h2⟩ := hxr l
    by_cases he : l = j
    · subst l
      simp only [singleTest, eq_self, ite_true, abs_lt]
      constructor <;> nlinarith
    · have hp := hpos l he
      simp only [singleTest, ite_eq_right he, sub_zero, ite_self, abs_lt]
      constructor <;> nlinarith
  · refine hl v x hx _ 0.862 (by norm_num) ?_
    intro l
    obtain ⟨h1,h2⟩ := hxr l
    by_cases he : l = j
    · subst l
      simp only [singleTest, eq_self, ite_true, abs_lt]
      constructor <;> linarith
    have hp := hpos l he
    by_cases hi : l = i
    · subst l
      simp only [singleTest, ite_eq_right hj.symm, eq_self, ite_true, abs_lt]
      constructor <;> linarith
    have hlo : 0.2 ≤ reflectAt v x l := by
      by_contra! hbad
      apply hd l hi he
      let u := flipAt v j
      have heq : diagonal (flipAt u l) = inward u (singleTest l l 0 1) := by
        ext k
        by_cases hk : k = l
        · subst k
          cases h : u l <;> simp [inward,singleTest,diagonal,signedVertex,flipAt,h]
        · simp [inward,singleTest,diagonal,signedVertex,flipAt,hk]
      rw [heq]
      refine hl u x hx _ 0.4 (by norm_num) ?_
      intro k
      have hk0 : 0 ≤ reflectAt u x k := hn k
      have hk1 := (abs_le.mp (reflected_bound u (ho (hK.frontier_subset hx)) k)).2
      by_cases hk : k = l
      · subst k
        have hu : reflectAt u x l = reflectAt v x l := by
          simp [u,reflectAt,signedVertex,flipAt,he]
        simp only [singleTest,eq_self,ite_true,abs_lt]
        constructor <;> linarith
      · simp only [singleTest,ite_eq_right hk,abs_lt]
        constructor <;> linarith
    simp only [singleTest,ite_eq_right he,ite_eq_right hi,abs_lt]
    constructor <;> linarith

end NearCube
