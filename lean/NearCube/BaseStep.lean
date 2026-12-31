-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Profiles

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem base_step {d : ℕ} (hd : 1 ≤ d) {B : Set (Euc d)}
    (hB : IsConvexBody B) :
    ∃ U : Finset (Euc d), U.card ≤ illuminationNumber B ∧
      ∀ b ∈ B, ∃ u ∈ U, b + u ∈ interior B := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨V, hcard, hV⟩ := exists_minLights_attained hB hB.frontier_subset
  have hAll : IlluminatesSet B V B := by
    apply illuminates_of_illuminates_extremePoints hB
    intro x hx
    exact hV x (hB.extremePoints_subset_frontier hx)
  let ι := {p : Euc d × ℝ // p.1 ∈ V ∧ 0 < p.2}
  let W (p : ι) : Set (Euc d) :=
    (fun b : Euc d => b + p.val.2 • p.val.1) ⁻¹' interior B
  have hOpen (p : ι) : IsOpen (W p) := by
    have hc : Continuous (fun b : Euc d => b + p.val.2 • p.val.1) :=
      continuous_id.add continuous_const
    exact isOpen_interior.preimage hc
  have hCover : B ⊆ ⋃ p : ι, W p := by
    intro b hb
    obtain ⟨u, hu, hill⟩ := hAll b hb
    obtain ⟨s, hs, hbs⟩ := hill.2
    refine Set.mem_iUnion.mpr ⟨⟨(u, s), hu, hs⟩, ?_⟩
    exact hbs
  obtain ⟨S, hS⟩ := hB.isCompact.elim_finite_subcover W hOpen hCover
  have hSelect : ∀ b ∈ B, ∃ p ∈ S, b + p.val.2 • p.val.1 ∈ interior B := by
    intro b hb
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hS hb)
    obtain ⟨hpS, hbp⟩ := Set.mem_iUnion.mp hp
    exact ⟨p, hpS, hbp⟩
  have hSne : S.Nonempty := by
    obtain ⟨b, hb⟩ := hB.nonempty
    obtain ⟨p, hp, _⟩ := hSelect b hb
    exact ⟨p, hp⟩
  obtain ⟨p, _, hmin⟩ := S.exists_min_image (fun q : ι => q.val.2) hSne
  refine ⟨V.image (fun u => p.val.2 • u), ?_, ?_⟩
  · change _ ≤ minLights B (frontier B)
    rw [← hcard]
    exact Finset.card_image_le
  · intro b hb
    obtain ⟨q, hq, hbq⟩ := hSelect b hb
    refine ⟨p.val.2 • q.val.1, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨q.val.1, q.property.1, rfl⟩
    · exact Illuminates.mono hB.convex hb q.property.2 hbq
        p.property.2 (hmin q hq)

end NearCube
