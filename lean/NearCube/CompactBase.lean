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

theorem compact_base (hd : 1 ≤ d) (h : IsConvexBody B) :
    ∃ (U : Finset (Euc d)) (G : Euc d → Set (Euc d)),
      U.card ≤ illuminationNumber B ∧ (∀ b ∈ B, ∃ u ∈ U, b ∈ G u) ∧
      ∀ u ∈ U, IsCompact (G u) ∧ G u ⊆ B ∧ ∀ b ∈ G u, b + u ∈ interior B := by
  obtain ⟨U,hU,hu⟩ := base_step hd h
  let O : U → Set (Euc d) := fun v => (fun x => x + v.val) ⁻¹' interior B
  have hop (v : U) : IsOpen (O v) := isOpen_interior.preimage (continuous_id.add continuous_const)
  have hcov : B ⊆ ⋃ v, O v := by
    intro b hb
    obtain ⟨u,hv,hb'⟩ := hu b hb
    exact Set.mem_iUnion.mpr ⟨⟨u,hv⟩,hb'⟩
  obtain ⟨C,hC,hc,hs⟩ := exists_subset_iUnion_closed_subset h.isClosed hop
    (fun _ _ => Set.toFinite _) hcov
  let G : Euc d → Set (Euc d) := fun v => if hv : v ∈ U then B ∩ C ⟨v,hv⟩ else ∅
  refine ⟨U,G,hU,?_,?_⟩
  · intro b hb
    obtain ⟨v,hv⟩ := mem_iUnion.mp (hC hb)
    refine ⟨v.val,v.property,?_⟩
    simpa only [G,dif_pos v.property] using (show b ∈ B ∩ C v from ⟨hb,hv⟩)
  · intro v hv
    simp only [G,dif_pos hv]
    exact ⟨h.isCompact.inter_right (hc _),inter_subset_left,fun b hb => hs _ hb.2⟩

end NearCube
