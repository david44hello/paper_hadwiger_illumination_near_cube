-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Profiles

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem hull_sections {m k : ℕ} (p : Profile m k) (y : Euc m) (hy : y ∈ hull p) :
    ∃ f : Profile m k → Euc m, Continuous f ∧ f p = y ∧ ∀ q, f q ∈ hull q := by
  let S : Set (Euc m) := {z | ∃ f : Profile m k → Euc m,
    Continuous f ∧ f p = z ∧ ∀ q, f q ∈ hull q}
  have hS : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    obtain ⟨f, hf, hfp, hfq⟩ := hu
    obtain ⟨g, hg, hgp, hgq⟩ := hv
    refine ⟨fun q => a • f q + b • g q, ?_, ?_, ?_⟩
    · exact (hf.const_smul a).add (hg.const_smul b)
    · change a • f p + b • g p = a • u + b • v
      rw [hfp, hgp]
    · intro q
      have hc : Convex ℝ (hull q) := convex_convexHull ℝ _
      exact hc (hfq q) (hgq q) ha hb hab
  have hsub : Set.range (fun j => (p j).val) ⊆ S := by
    rintro _ ⟨j, rfl⟩
    refine ⟨fun q => (q j).val, ?_, rfl, ?_⟩
    · have hj : Continuous (fun q : Profile m k => q j) := continuous_apply j
      exact continuous_subtype_val.comp hj
    · intro q
      exact subset_convexHull ℝ (Set.range fun i => (q i).val) ⟨j, rfl⟩
  exact convexHull_min hsub hS hy

theorem profile_choice {m k : ℕ} {F : Set (Euc m)} (hF : F ∈ faceFamily m k)
    {x : Euc m} (hx : x ∈ F) :
    ∃ p : Profile m k, start p = x ∧ hull p ⊆ F := by
  have contacts : ∀ j : Label m k, ∃ z : ↥(face m k j),
      z.val ∈ F ∧ (j = none → z.val = x) := by
    intro j
    cases j with
    | none =>
      exact ⟨⟨x, hF.2.2.1 hx⟩, hx, fun _ => rfl⟩
    | some t =>
      rcases t with ⟨H, w⟩
      obtain ⟨z, hz, hzw⟩ := hF.2.2.2 H.val H.property w
      have hface : z ∈ face m k (some (H, w)) := by
        exact ⟨hF.2.2.1 hz, hzw⟩
      refine ⟨⟨z, hface⟩, hz, ?_⟩
      intro h
      cases h
  let p : Profile m k := fun j => Classical.choose (contacts j)
  have hp : ∀ j : Label m k, (p j).val ∈ F ∧ (j = none → (p j).val = x) :=
    fun j => Classical.choose_spec (contacts j)
  refine ⟨p, (hp none).2 rfl, ?_⟩
  unfold hull
  refine convexHull_min ?_ hF.2.1
  rintro _ ⟨j, rfl⟩
  exact (hp j).1

end NearCube
