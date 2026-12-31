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

theorem three_group_assemble {G : Set (Euc d)}
    (hc : ∀ z ∈ frontier K, ∃ w, z ∈ edgeCell K w)
    (he : ∀ w : Word 3, marked K w → ∃ V : Prism d,
      ∀ z ∈ edgeCell K w, z.1 ∈ G → Illuminates K V z)
    (hr : ∀ w : Word 3, ¬ marked K w → ∀ X : Set (Prism d),
      IsCompact X → X ⊆ edgeCell K w → (∀ z ∈ X, z.1 ∈ G) →
      (∀ z ∈ X, ∀ v, marked K v → z ∉ edgeCell K v) →
      ∃ V : Prism d, ∀ z ∈ X, Illuminates K V z)
    (hclosed : ∀ w, IsCompact (edgeCell K w)) (hG : IsCompact G) :
    ∃ L : Word 3 → Prism d, ∀ z ∈ frontier K, z.1 ∈ G → ∃ w, Illuminates K (L w) z := by
  have chooseE (w : Word 3) : ∃ V : Prism d, marked K w →
      ∀ z ∈ edgeCell K w, z.1 ∈ G → Illuminates K V z := by
    by_cases hw : marked K w
    · obtain ⟨V,hV⟩ := he w hw
      exact ⟨V,fun _ => hV⟩
    · exact ⟨0,fun h' => (hw h').elim⟩
  choose E hE using chooseE
  let R : Set (Prism d) := {z | ∀ v, marked K v → ¬ Illuminates K (E v) z}
  have hR : IsClosed R := by
    simp only [R,Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      (isOpen_illuminated_points K (E v)).isClosed_compl
  have chooseR (w : Word 3) : ∃ V : Prism d, ¬ marked K w →
      ∀ z ∈ edgeCell K w, z.1 ∈ G → z ∈ R → Illuminates K V z := by
    by_cases hw : marked K w
    · exact ⟨0,fun h' => (h' hw).elim⟩
    let X := edgeCell K w ∩ (Prod.fst ⁻¹' G ∩ R)
    have hX : IsCompact X := (hclosed w).inter_right
      ((hG.isClosed.preimage continuous_fst).inter hR)
    obtain ⟨V,hV⟩ := hr w hw X hX inter_subset_left
      (fun _ hz => hz.2.1)
      (fun z hz v hv hz' => hz.2.2 v hv (hE v hv z hz' hz.2.1))
    exact ⟨V,fun _ z hz hu hzr => hV z ⟨hz,hu,hzr⟩⟩
  choose V hV using chooseR
  refine ⟨fun w => if marked K w then E w else V w,?_⟩
  intro z hz hu
  by_cases hzr : z ∈ R
  · obtain ⟨w,hw⟩ := hc z hz
    have hn : ¬ marked K w := fun hm => hzr w hm (hE w hm z hw hu)
    exact ⟨w,by simpa [hn] using hV w hn z hw hu hzr⟩
  · change ¬ ∀ v, marked K v → ¬ Illuminates K (E v) z at hzr
    push Not at hzr
    obtain ⟨w,hw,he'⟩ := hzr
    exact ⟨w,by simpa [hw] using he'⟩

theorem three_assemble (h : faceHyp 1 B K)
    {U : Finset (Euc d)} {G : Euc d → Set (Euc d)}
    (hU : U.card ≤ illuminationNumber B) (hg : ∀ b ∈ B, ∃ u ∈ U, b ∈ G u)
    (hc : ∀ z ∈ frontier K, ∃ w, z ∈ edgeCell K w)
    (he : ∀ u ∈ U, ∀ w : Word 3, marked K w → ∃ V : Prism d,
      ∀ z ∈ edgeCell K w, z.1 ∈ G u → Illuminates K V z)
    (hr : ∀ u ∈ U, ∀ w : Word 3, ¬ marked K w → ∀ X : Set (Prism d),
      IsCompact X → X ⊆ edgeCell K w → (∀ z ∈ X, z.1 ∈ G u) →
      (∀ z ∈ X, ∀ v, marked K v → z ∉ edgeCell K v) →
      ∃ V : Prism d, ∀ z ∈ X, Illuminates K V z)
    (hclosed : ∀ w, IsCompact (edgeCell K w))
    (hG : ∀ u ∈ U, IsCompact (G u)) :
    illuminationNumber K ≤ 2^3 * illuminationNumber B := by
  have cover (u : U) : ∃ L : Word 3 → Prism d, ∀ z ∈ frontier K, z.1 ∈ G u →
      ∃ w, Illuminates K (L w) z :=
    three_group_assemble hc (he _ u.property) (hr _ u.property) hclosed (hG _ u.property)
  choose L hL using cover
  let V := Finset.univ.image (fun p : Word 3 × U => L p.2 p.1)
  have hv : IlluminatesSet K V (frontier K) := by
    intro z hz
    obtain ⟨u,hu,hgu⟩ := hg z.1 (h.2.2.1 (h.2.1.frontier_subset hz)).1
    obtain ⟨w,hw⟩ := hL ⟨u,hu⟩ z hz hgu
    exact ⟨_,Finset.mem_image.mpr ⟨(w,⟨u,hu⟩),Finset.mem_univ _,rfl⟩,hw⟩
  calc
    illuminationNumber K ≤ V.card := minLights_le_of_illuminatesSet hv
    _ ≤ (Finset.univ : Finset (Word 3 × U)).card := Finset.card_image_le
    _ = 2^3 * U.card := by simp [Word]
    _ ≤ _ := Nat.mul_le_mul_left _ hU

end NearCube
