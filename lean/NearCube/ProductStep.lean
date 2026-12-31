-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Profiles

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

theorem product_step {d m : ℕ} {B : Set (Euc d)} {K : Set (Euc d × Euc m)}
    (hK : IsConvexBody K) (hB : Prod.fst '' K ⊆ B) {c : Euc m}
    (hc : ∀ b ∈ interior B, (b,c) ∈ interior K)
    {U : Finset (Euc d)} (hu : ∀ b ∈ B, ∃ u ∈ U, b + u ∈ interior B)
    {V : Finset (Euc m)} (hv : (0 : Euc m) ∉ V)
    {ε : ℝ} (he : 0 < ε)
    (step : ∀ b z, (b,z) ∈ K → ∃ v ∈ V, ∃ t : ℝ, 0 < t ∧ ε*t < 1 ∧
      ∃ y ∈ sliceAt K b, (1-ε*t) • y + (ε*t) • c = z + t • v) :
    illuminationNumber K ≤ U.card * V.card := by
  let f : Euc d × Euc m → Euc d × Euc m := fun p => (ε • p.1, p.2)
  let W := (U ×ˢ V).image f
  have hW : IlluminatesSet K W (frontier K) := by
    rintro ⟨b, z⟩ hx
    have hxK : (b, z) ∈ K := hK.frontier_subset hx
    have hb : b ∈ B := hB ⟨(b, z), hxK, rfl⟩
    obtain ⟨u, huU, hbu⟩ := hu b hb
    obtain ⟨v, hvV, t, ht, het, y, hy, hyz⟩ := step b z hxK
    refine ⟨(ε • u, v), ?_, ?_, t, ht, ?_⟩
    · exact Finset.mem_image.mpr
        ⟨(u, v), Finset.mem_product.mpr ⟨huU, hvV⟩, rfl⟩
    · intro hzero
      have hv0 : v = 0 := congrArg Prod.snd hzero
      apply hv
      rw [← hv0]
      exact hvV
    · have hyK : (b, y) ∈ K := hy
      refine hK.convex.openSegment_interior_closure_subset_interior
        (hc (b + u) hbu) (subset_closure hyK) ?_
      refine ⟨ε * t, 1 - ε * t, mul_pos he ht, sub_pos.mpr het, by ring, ?_⟩
      apply Prod.ext
      · change (ε * t) • (b + u) + (1 - ε * t) • b =
          b + t • (ε • u)
        rw [smul_smul t ε, mul_comm t ε, smul_add, sub_smul, one_smul]
        abel
      · change (ε * t) • c + (1 - ε * t) • y = z + t • v
        rw [add_comm, hyz]
  calc
    illuminationNumber K ≤ W.card := minLights_le_of_illuminatesSet hW
    _ ≤ (U ×ˢ V).card := Finset.card_image_le
    _ = U.card * V.card := Finset.card_product _ _

end NearCube
