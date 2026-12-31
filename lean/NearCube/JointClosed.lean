-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EqualData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ} {H : Finset (Fin m)} {y : Euc m} {b v : Word m}
  {u : Coords m} {a : Word m → Coords m}

private lemma joint_continuous_coord (i : Fin m) :
    Continuous (fun x : Euc m => x i) := by
  let L : Euc m →ₗ[ℝ] ℝ :=
    { toFun := fun x => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.continuous_of_finiteDimensional

private lemma joint_continuous_form {X : Type*} [TopologicalSpace X]
    {c : X → Coords m} {z : X → Euc m}
    (hc : Continuous c) (hz : Continuous z) :
    Continuous (fun p => form (c p) (z p)) := by
  simp only [form_apply]
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((continuous_apply i).comp hc).mul ((joint_continuous_coord i).comp hz)

private lemma joint_closed_exists {X : Type*} [TopologicalSpace X]
    {P : X → Euc m → Prop}
    (h : IsClosed {q : X × ↥(unitCube m) | P q.1 q.2.val}) :
    IsClosed {p : X | ∃ x ∈ unitCube m, P p x} := by
  letI : CompactSpace ↥(unitCube m) :=
    isCompact_iff_compactSpace.mp (unitCube_isPolytope m).isCompact
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro p hp
  change ¬ ∃ x ∈ unitCube m, P p x at hp
  have hsub : ({p} : Set X) ×ˢ (Set.univ : Set ↥(unitCube m)) ⊆
      {q : X × ↥(unitCube m) | P q.1 q.2.val}ᶜ := by
    rintro ⟨q, x⟩ ⟨hq, _⟩
    change q = p at hq
    subst q
    exact fun hpx => hp ⟨x.val, x.property, hpx⟩
  obtain ⟨U, V, hU, _, hpU, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ h.isOpen_compl hsub
  refine Filter.mem_of_superset (hU.mem_nhds (hpU (Set.mem_singleton p))) ?_
  intro q hq
  change ¬ ∃ x ∈ unitCube m, P q x
  rintro ⟨x, hx, hqx⟩
  have hmem : (q, (⟨x, hx⟩ : ↥(unitCube m))) ∈ U ×ˢ V :=
    ⟨hq, hV (Set.mem_univ _)⟩
  exact (hUV hmem) hqx

private lemma joint_closed_face (H : Finset (Fin m)) (v : Word m) :
    IsClosed {p : Euc m × (Word m → Coords m) |
      ∃ x ∈ unitCube m,
        (∀ i ∉ H, x i = cubeCorner v i) ∧
        ∀ w, form (p.2 w) x ≤ form (p.2 w) p.1} := by
  apply joint_closed_exists
  simp only [Set.setOf_and, Set.setOf_forall]
  apply IsClosed.inter
  · refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
    exact isClosed_eq
      ((joint_continuous_coord i).comp (continuous_subtype_val.comp continuous_snd))
      continuous_const
  · refine isClosed_iInter fun w => ?_
    have hc : Continuous
        (fun q : (Euc m × (Word m → Coords m)) × ↥(unitCube m) => q.1.2 w) :=
      (continuous_apply w).comp continuous_fst.snd
    exact isClosed_le
      (joint_continuous_form hc (continuous_subtype_val.comp continuous_snd))
      (joint_continuous_form hc continuous_fst.fst)

theorem joint_closed (k m : ℕ) :
    IsClosed {p : Euc m × (Word m → Coords m) | joint k p.1 p.2} := by
  simp only [joint, Set.setOf_forall]
  exact isClosed_iInter fun H => isClosed_iInter fun _ =>
    isClosed_iInter fun v => joint_closed_face H v

end NearCube
