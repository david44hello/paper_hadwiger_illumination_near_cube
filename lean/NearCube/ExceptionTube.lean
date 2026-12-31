-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ExceptionRoute

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

variable {x : Euc n} {b : ℕ} {δ : ℝ}

theorem target_open (A : Finset (Word n)) (v : Word n) :
    IsOpen {p : ℝ × Euc n | regularTarget A v p.2 p.1} := by
  simp only [regularTarget,Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall]
  refine isOpen_iUnion fun w => IsOpen.inter ?_ ?_
  · by_cases h : w ∈ A <;> simp [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
    IsOpen.inter ?_ (isOpen_lt (by fun_prop) (by fun_prop))
  by_cases h : i ∈ flipsInto w A <;> simp [h]

theorem regular_tube (h : IsConvexBody K) (hs : B ⊆ absent K) (hb : separated 2 B)
    {d : Euc n} (hl : ∀ x ∈ frontier K ∩ exceptionZone c B, Illuminates K d x) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ x ∈ frontier K, Illuminates K d x ∨
      ∀ v, regularTarget (insert c B) v x δ := by
  let S : Set (ℝ × Euc n) := {p | Illuminates K d p.2} ∪
    ⋂ v, {p | regularTarget (insert c B) v p.2 p.1}
  have ho : IsOpen S := ((isOpen_illuminated_points K d).preimage continuous_snd).union
    (isOpen_iInter_of_finite (target_open _))
  have hz : ({0}:Set ℝ) ×ˢ frontier K ⊆ S := by
    rintro ⟨e,x⟩ ⟨he,hx⟩
    change e = 0 at he
    subst e
    by_cases hh : x ∈ exceptionZone c B
    · exact Or.inl (hl x ⟨hx,hh⟩)
    exact Or.inr (mem_iInter.mpr (zone_route hs hb (h.frontier_subset hx) hh))
  have hf := h.isCompact.of_isClosed_subset isClosed_frontier h.frontier_subset
  obtain ⟨U,W,h1,h2,h3,h4,ht⟩ := generalized_tube_lemma isCompact_singleton hf ho hz
  have h0 : ({0} : Set ℝ) ⊆ U := by assumption
  have hU : IsOpen U := by assumption
  have hW : frontier K ⊆ W := by assumption
  have hu : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ U :=
    mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (h0 (mem_singleton 0)))
  have hp : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have hd : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨δ,hu',hp',hd'⟩ := (hu.and (hp.and hd)).exists
  refine ⟨δ,hp',hd',fun x hx => ?_⟩
  rcases ht (show (δ,x) ∈ U ×ˢ W from ⟨hu',hW hx⟩) with ht|ht
  · exact Or.inl ht
  exact Or.inr (mem_iInter.mp ht)

end NearCube
