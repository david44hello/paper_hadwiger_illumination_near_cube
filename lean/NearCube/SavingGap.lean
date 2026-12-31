-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SavingData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {x y z : Euc m} {δ η : ℝ} {u : Fin m → ℝ}

variable {t ε γ ρ : ℝ} {F Z : Set (Euc m)}

theorem savings_gap (hc : IsCompact Z) (h : ∀ b ∈ D, cubeCorner b ∉ Z) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧ ∀ z ∈ Z, ∀ b ∈ D, ∃ i, ρ ≤ |z i - cubeCorner b i| := by
  let S : Set (ℝ × Euc m) := ⋂ b : ↥D, ⋃ i, {a | a.1 < |a.2 i - cubeCorner b.val i|}
  have ho : IsOpen S := by
    refine isOpen_iInter_of_finite fun b => isOpen_iUnion fun i => isOpen_lt continuous_fst ?_
    fun_prop
  have hz : ({0}:Set ℝ) ×ˢ Z ⊆ S := by
    rintro ⟨e,z⟩ ⟨he,hz⟩
    change e = 0 at he
    subst e
    refine mem_iInter.mpr fun b => mem_iUnion.mpr ?_
    by_contra hn
    apply h b.val b.property
    have heq : z = cubeCorner b.val := by
      ext i
      by_contra hh
      exact hn ⟨i,abs_pos.mpr (sub_ne_zero.mpr hh)⟩
    rwa [← heq]
  obtain ⟨U,W,h1,h2,h3,h4,hs⟩ := generalized_tube_lemma isCompact_singleton hc ho hz
  have h0 : ({0} : Set ℝ) ⊆ U := by assumption
  have hU : IsOpen U := by assumption
  have hW : Z ⊆ W := by assumption
  have hu : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ ∈ U :=
    mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (h0 (mem_singleton 0)))
  have hp : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ := self_mem_nhdsWithin
  have hl : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ < 1/2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  obtain ⟨ρ,hu',hp',hl'⟩ := (hu.and (hp.and hl)).exists
  refine ⟨ρ,hp',hl'.le,?_⟩
  intro z hz b hb
  obtain ⟨i,hi⟩ := mem_iUnion.mp (mem_iInter.mp
    (hs (show (ρ,z) ∈ U ×ˢ W from ⟨hu',hW hz⟩)) ⟨b,hb⟩)
  exact ⟨i,le_of_lt hi⟩

theorem choose_margin (m : ℕ) (hγ : 0 < γ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/8 ∧ 2*(m:ℝ)*η < γ := by
  have ht : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η := self_mem_nhdsWithin
  have hl : ∀ᶠ η in 𝓝[>] (0:ℝ), η < 1/8 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  have hs : ∀ᶠ η in 𝓝[>] (0:ℝ), 2*(m:ℝ)*η < γ := by
    refine mem_nhdsWithin_of_mem_nhds ((isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_)
    simpa using hγ
  obtain ⟨η,hp,hl',hs'⟩ := (ht.and (hl.and hs)).exists
  exact ⟨η,hp,hl'.le,hs'⟩

end NearCube
