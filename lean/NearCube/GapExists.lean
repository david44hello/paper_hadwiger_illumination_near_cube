-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.GapData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

theorem gap_data (ha : alphaStar < α) (hu : α < 1) : Nonempty (GapData α) := by
  obtain ⟨a,ha',ha1⟩ := exists_between ha
  let r := min 0.005 ((α-a)/10)
  have hr : 0 < r := lt_min (by norm_num) (div_pos (sub_pos.mpr ha1) (by norm_num))
  have hr' : r ≤ 0.005 := min_le_left _ _
  have hroom : a + 10*r ≤ α := by linarith [show r ≤ (α-a)/10 from min_le_right _ _]
  obtain ⟨h,L,hp,hq,hl,hw⟩ := choose_window ha' hr
  have hd := advance_drop_pos hr L
  obtain ⟨k,hk⟩ := exists_nat_gt (1/stepDrop r L)
  have hk' : 1 ≤ k * stepDrop r L := (div_lt_iff₀ hd).mp hk |>.le
  let ε := min 0.001 (r^2/4/2^k)
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  let η := signFloor h L (r/2)
  have hn : 0 < η := sign_floor_pos hp L (half_pos hr)
  let β := min (ε/8) (ε/8*η)
  have hb : 0 < β := lt_min (by positivity) (by positivity)
  refine ⟨⟨a,r,h,L,ε,β,k,by linarith [alpha_star_bounds.1],hu.le,hr,hr',hroom,
    hp,hq,hl,hw,hk',he,min_le_left _ _,min_le_right _ _,hb,?_⟩⟩
  have h1 : β ≤ ε/8 := min_le_left _ _
  have h2 : β/η ≤ ε/8 := (div_le_iff₀ hn).mpr (min_le_right _ _)
  change β + β/η ≤ ε/4
  linarith

variable {g : GapData α}

theorem GapReady.many (hg : GapReady g m) (hh : (m:ℝ)/25 ≤ H.card) :
    4 ≤ H.card ∧ 2/(H.card:ℝ) ≤ g.ε/4 := by
  have hs : (100:ℝ) ≤ m := by exact_mod_cast hg.size
  have hn : (4:ℝ) ≤ H.card := by linarith
  refine ⟨by exact_mod_cast hn,?_⟩
  rw [div_le_iff₀ (by linarith : 0 < (H.card:ℝ))]
  linarith [hg.correction,mul_le_mul_of_nonneg_left hh g.epos.le]

end NearCube
