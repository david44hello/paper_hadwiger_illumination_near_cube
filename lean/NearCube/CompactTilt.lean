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

theorem compact_tilt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F X : Set E} {v u : E}
    (h : IsConvexBody F) (hx : IsCompact X) (hb : X ⊆ frontier F)
    (hv : v ≠ 0) (hl : liftTest F X v u) :
    ∃ V : E, ∀ x ∈ X, Illuminates F V x := by
  let C : Set (E × (E →L[ℝ] ℝ)) :=
    (X ×ˢ Metric.sphere 0 1) ∩ {p | 0 ≤ p.2 u ∧ ∀ y ∈ F, p.2 y ≤ p.2 p.1}
  have hc : IsCompact C := by
    refine (hx.prod (isCompact_sphere _ _)).inter_right ?_
    simp only [Set.setOf_and,Set.setOf_forall]
    refine IsClosed.inter (isClosed_le continuous_const (by fun_prop)) ?_
    refine isClosed_iInter fun y => isClosed_iInter fun _ => ?_
    apply isClosed_le <;> fun_prop
  let O : Set (ℝ × E × (E →L[ℝ] ℝ)) := {q | q.2.2 (v + q.1 • u) < 0}
  have ho : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  have h0 : ({0} : Set ℝ) ×ˢ C ⊆ O := by
    rintro ⟨t,x,g⟩ ⟨rfl,⟨hX,hg⟩,hu,hs⟩
    have hg' : g.toLinearMap ≠ 0 := by
      intro hh
      have gz : g = 0 := by
        ext y
        exact DFunLike.congr_fun hh y
      simpa [gz] using hg
    have ht := hl x hX g.toLinearMap ⟨h.frontier_subset (hb hX),hg',hs⟩
    have hh : g v < 0 := lt_of_le_of_ne ht.1 fun he => (ht.2 he).not_ge hu
    change g (v + (0:ℝ) • u) < 0
    simpa using hh
  obtain ⟨A,D,h1,h2,h3,h4,ht⟩ :=
    generalized_tube_lemma isCompact_singleton hc ho h0
  have ha : IsOpen A := by assumption
  have hz : ({0} : Set ℝ) ⊆ A := by assumption
  have hd : C ⊆ D := by assumption
  have hn : ∀ᶠ t : ℝ in 𝓝[>] 0, v + t • u ≠ 0 := by
    have hn' : ∀ᶠ t : ℝ in 𝓝 0, v + t • u ≠ 0 := by
      apply (isOpen_ne_fun (by fun_prop : Continuous fun t : ℝ => v + t • u)
        continuous_const).mem_nhds
      simpa using hv
    exact hn'.filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ha',hv',ht'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ A from
    mem_nhdsWithin_of_mem_nhds (ha.mem_nhds (hz rfl))).and
    (hn.and self_mem_nhdsWithin)).exists
  change 0 < t at ht'
  refine ⟨v + t • u, fun x hX =>
    (illuminates_iff_forall_outwardNormal_neg h (hb hX) hv').2 ?_⟩
  intro f hf
  rcases lt_or_ge (f u) 0 with hu | hu
  · rw [map_add,map_smul,smul_eq_mul]
    exact add_neg_of_nonpos_of_neg (hl x hX f hf).1 (mul_neg_of_pos_of_neg ht' hu)
  let L := f.toContinuousLinearMap
  have hp : 0 < ‖L‖ := norm_pos_iff.mpr fun he => hf.2.1 (by
    ext y; exact DFunLike.congr_fun he y)
  let g := ‖L‖⁻¹ • L
  have he (y : E) : g y = ‖L‖⁻¹ * f y := rfl
  have hm : (x,g) ∈ C := by
    refine ⟨⟨hX,?_⟩,?_,?_⟩
    · change g ∈ Metric.sphere 0 1
      rw [Metric.mem_sphere,dist_zero_right]
      simp [g,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,hp.ne']
    · exact mul_nonneg (inv_pos.mpr hp).le hu
    · exact fun y hy => mul_le_mul_of_nonneg_left (hf.2.2 _ hy) (inv_pos.mpr hp).le
  have hg : g (v + t • u) < 0 := ht (show (t,x,g) ∈ A ×ˢ D from ⟨ha',hd hm⟩)
  rw [he] at hg
  exact neg_of_mul_neg_right hg (inv_pos.mpr hp).le

end NearCube
