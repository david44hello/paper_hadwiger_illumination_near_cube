-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ColorWindow
public import NearCube.ColorHit

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m j a b s : ℕ} {w u : Word m} {i k : Fin m}
  {X I D : Type} {r t ε : ℝ}

theorem density_upper (m : ℕ) : sphereDensity codeSize m ≤ 1 := by
  rw [sphereDensity,div_le_one (by positivity),mul_comm]
  exact_mod_cast code_sphere_bound m

theorem density_lower (m : ℕ) : 1 ≤ sphereDensity coverSize m := by
  rw [sphereDensity,one_le_div (by positivity),mul_comm]
  exact_mod_cast cover_sphere_bound m

/-- Proposition 26.3. Unit-ball packing and covering densities in the
binary cube both tend to one through all natural dimensions. -/
theorem binary_density : kabatianskyPanchenko := by
  refine ⟨tendsto_order.mpr ⟨?_,?_⟩,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro x hx
    let δ := min (1/4:ℝ) ((1-x)/8)
    have hd : 0 < δ := lt_min (by norm_num) (by linarith)
    have hd' : δ ≤ 1/4 := min_le_left _ _
    obtain ⟨s,b,hs,hb,ht,hu⟩ := color_ratio_hit (by norm_num : (0:ℝ) < 1)
      (by linarith : 1 < 1+δ) (by linarith)
    have h := (near_density (s := s) hb hd hd'
      (lt_trans (by linarith : 1-δ < 1) ht) hu).1
    have hx' : x < 1-4*δ := by linarith [show δ ≤ (1-x)/8 from min_le_right _ _]
    exact (density_pack hs hb ht).mono fun _ h' => (hx'.trans h).trans_le h'
  · exact fun _ hx => Eventually.of_forall fun m => (density_upper m).trans_lt hx
  · exact fun _ hx => Eventually.of_forall fun m => hx.trans_le (density_lower m)
  intro x hx
  let δ := min (1/4:ℝ) ((x-1)/8)
  have hd : 0 < δ := lt_min (by norm_num) (by linarith)
  have hd' : δ ≤ 1/4 := min_le_left _ _
  obtain ⟨s,b,_,hb,hl,ht⟩ := color_ratio_hit (by linarith : 0 < 1-δ)
    (by linarith : 1-δ < 1) (by norm_num)
  have h := (near_density (s := s) hb hd hd' hl
    (lt_trans ht (by linarith : 1 < 1+δ))).2
  have hx' : 1+4*δ < x := by linarith [show δ ≤ (x-1)/8 from min_le_right _ _]
  exact (density_cover (s := s) hb ht).mono fun _ h' => h'.trans_lt (h.trans hx')

end NearCube
