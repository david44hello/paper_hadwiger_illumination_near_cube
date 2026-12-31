-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SlabTest
public import NearCube.SlabBody
public import NearCube.SlabVertex
public import NearCube.Recenter

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {w : Coords n} {S : SlabSigns n} {b μ p : ℝ}
  {M : Euc n ≃ₗ[ℝ] Euc n} {D : Fin n → Four → ℝ}

/-- The four slabs have the specified distance even when the affine frame
and the center of the inner cube may both vary. -/
theorem slab_exact (hw : lightWeights w) (hs : balancedSlabs w S) (hp : capRange p) :
    slabs w S (1-2*p) ∈ symmetricLevel n p ∧
    (omissions (slabs w S (1-2*p))).card ≤ 8 * weightCount w p := by
  let b := 1 - 2*p
  let F := slabs w S b
  have hb : 0 < b := by unfold b; linarith [(cap_interval hp).2.1]
  have hu : b ≤ 1 := (cap_interval hp).2.2.le
  obtain ⟨hF,hsym,hi,ho⟩ := slab_body hw hs hb hu
  have hneg (x : Euc n) : x ∈ F ↔ (2:ℝ) • (0 : Euc n) - x ∈ F := by
    simpa only [smul_zero,zero_sub] using hsym x
  refine ⟨⟨hF,⟨0,hneg⟩,?_⟩,slab_vertices hw hs p⟩
  change cubeDistance F = b⁻¹
  apply le_antisymm
  · apply distance_le_of_inner hF ((one_le_inv₀ hb).mpr hu)
      (G := AffineEquiv.refl ℝ (Euc n)) (z := 0)
    · simpa using hi
    · simpa using ho
  by_contra! hd
  obtain ⟨hd',G,z,hin,hout⟩ := distance_attained hF
  let t := cubeDistance F
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one hd'
  have hμ : b < t⁻¹ := by
    rw [lt_inv_comm₀ hb ht]
    exact hd
  obtain ⟨ha,hc,he⟩ := symmetric_sandwich hF 0 hneg G z hin hout
  have heq : G.trans (AffineEquiv.constVAdd ℝ (Euc n) (-G 0)) '' F = G.linear '' F := by
    ext y
    change (∃ x ∈ F, _ = y) ↔ ∃ x ∈ F, G.linear x = y
    refine exists_congr fun x => and_congr_right fun _ => ?_
    rw [he,sub_zero]
  rw [heq] at ha hc
  exact slab_no_stretch hw hs (cap_interval hp).1 hμ ha hc hi

theorem slab_cost (hn : 1 ≤ n) (hw : lightWeights w) (hs : balancedSlabs w S)
    (hp : capRange p) : deficit (slabs w S (1-2*p)) ≤ 8 * weightCount w p := by
  let F := slabs w S (1-2*p)
  obtain ⟨hF,hl⟩ := slab_exact hw hs hp
  have hfo : F ⊆ Q n := fun _ hx => hx.1
  have hd : denseImage F (8 * weightCount w p) :=
    ⟨AffineEquiv.refl ℝ (Euc n),by simpa using hfo,by simpa [omissions,F] using hl⟩
  obtain ⟨E,hE,hc⟩ := cube_change n
  obtain ⟨G,hg,ha,_⟩ := unit_from_dense hd hE hc
  have hv := vertices_lower hn (hF.1.affine_image G) hg
  rw [illuminationNumber_affine_image] at hv
  change 2^n ≤ illuminationNumber F + (absent (G '' F)).card at hv
  change 2^n - illuminationNumber F ≤ _
  omega

end NearCube
