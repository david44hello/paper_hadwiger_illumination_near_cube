-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FlatPool

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S A T : Finset (Word m)} {r : Word m → Coords m}
  {v w u : Word m} {i j : Fin m} {x z d : Euc m} {t : ℝ} {a : Coords m}

variable {V : CutPool m}

theorem pool_enough (hm : 1 ≤ m) (hr : cutRadii S r) (ha : A ⊆ S) (hp : poolPositive V)
    (hc : ∀ v ∉ A, hasCorner V S r v)
    (he : ∀ v i, flipAt v i ∈ S → ¬ supplies V r v i → flipAt v i ∉ A ∧
      (cutTouch S r v i → supplies V r (flipAt v i) i)) :
    poolServes S r V := by
  have hcorner (v) (hv : v ∉ S) :
      ∃ p ∈ V, Illuminates (cutBody S r) (inwardAt p.1 p.2) (cubeCorner v) := by
    obtain ⟨a,ha',hh⟩ := hc v (fun h => hv (ha h))
    exact ⟨(v,a),ha',cut_light_corner hm hr hv (hp _ ha') hh⟩
  intro v i
  by_cases hv : v ∈ S
  case neg =>
    rw [cut_tip_other hv]
    exact hcorner v hv
  rcases (hr.1 v hv i).2.eq_or_lt with ht | ht
  · rw [cut_one hv ht]
    exact hcorner _ fun hw => by linarith [hr.2 v hv i hw,(hr.1 _ hw i).1]
  by_cases hs : supplies V r (flipAt v i) i
  · obtain ⟨a,ha',hh⟩ := hs
    exact ⟨(_,a),ha',cut_light_other hm hr hv ht (hp _ ha') hh⟩
  have hf := he (flipAt v i) i (by rw [flip_twice]; exact hv) hs
  rw [flip_twice] at hf
  have hex : ∃ a, (v,a) ∈ V ∧ (cutTouch S r v i → cutRow r v a i) := by
    by_cases h : cutTouch S r v i
    · obtain ⟨a,ha',hh⟩ := hf.2 (cut_touch_flip h)
      exact ⟨a,ha',fun _ => hh⟩
    obtain ⟨a,ha',_⟩ := hc _ hf.1
    exact ⟨a,ha',fun hh => (h hh).elim⟩
  obtain ⟨a,ha',hh⟩ := hex
  refine ⟨(v,a),ha',?_⟩
  have hx := cut_tip_mem hr v i
  rw [cutTip,if_pos hv] at hx ⊢
  exact cut_light_edge hm hr ⟨(hr.1 v hv i).1,ht⟩ hx (hp _ ha')
    (fun hw heq => hh ⟨hv,hw,by linarith⟩)

theorem pool_upper (hm : 3 ≤ m) (hr : cutRadii S r) (hl : poolServes S r V) :
    illuminationNumber (cutBody S r) ≤ V.card := by
  let f := fun p : Word m × Coords m => inwardAt p.1 p.2
  apply le_trans (cut_lit hm hr (V := V.image f) _) Finset.card_image_le
  intro v i
  obtain ⟨p,hp,he⟩ := hl v i
  exact ⟨f p,Finset.mem_image_of_mem _ hp,he⟩

end NearCube
