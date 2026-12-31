-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CompactBase
public import NearCube.CompactTilt
public import NearCube.ThreeAssemble
public import NearCube.ThreeClosed
public import NearCube.ThreeHorizontal
public import NearCube.ThreeForms
public import NearCube.ThreeShape
public import NearCube.ThreeCover
public import NearCube.ThreeAlgebra
public import NearCube.ThreeBound

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {d : ℕ} {K : Set (Prism d)} {B : Set (Euc d)}
  {w : Word 3} {i j : Triple} {s t : ℝ} {a : Coords 3}
  {z : Prism d} {u : Euc d} {x : Euc 3} {f : Prism d →ₗ[ℝ] ℝ}

private lemma horizontal_zero (h : faceHyp 1 B K) (hf : IsOutwardNormal K z f)
    (hu : z.1 + u ∈ interior B)
    (ha : ∀ x : Euc 3, ∀ b : Euc d,
      f (b,x) = f (b,cubeCorner w) + coordEval a w x)
    (hz : a = 0) : f (u,0) < 0 := by
  have he (b : Euc d) (y : Euc 3) : f (b,y) = f (b,0) := by
    rw [ha y, ha 0]; simp [hz,coordEval]
  apply three_horizontal h hf hu
  · intro b hb
    obtain ⟨⟨b',y⟩,hy,rfl⟩ := show b ∈ Prod.fst '' K by rwa [h.2.2.2.1]
    exact ⟨y,hy,by rw [he _ z.2,he _ y]⟩
  · by_contra! h0
    apply hf.2.1
    apply LinearMap.ext
    rintro ⟨b,y⟩
    exact (he b y).trans (h0 b)

private lemma tilt_marked (h : faceHyp 1 B K) (he : exceptional K w j)
    (hz : z ∈ edgeCell K w) (hu : z.1 + u ∈ interior B) (hf : IsOutwardNormal K z f) :
    f (0,cutSign w j) ≤ 0 ∧ (f (0,cutSign w j) = 0 → f (u,0) < 0) := by
  obtain ⟨a,ha,_,ha'⟩ := three_forms f w
  obtain ⟨_,i,s,t,x,hs,ht,hx,hz'⟩ := hz
  obtain ⟨hle,hb⟩ := three_bound h hf ha hs ht hx hz'
  rw [ha']
  by_cases h0 : a = 0
  · have hneg := horizontal_zero h hf hu ha h0
    simp [h0,hneg]
  have hh (hi : j ≠ i) : a i ≤ s*a i := by
    have hin := three_force (z := z) h he (h.2.2.1 hf.1).1 hi
    have hv : f (z.1,cubeCorner (flipAt w i)) ≤ f (z.1,z.2) := hf.2.2 _ hin
    rw [ha _ z.1,ha z.2,three_neighbor] at hv
    linarith
  have hs' := three_shrink hs hb hh h0
  exact ⟨hs'.le,fun he' => (hs'.ne he').elim⟩

private lemma tilt_ordinary (h : faceHyp 1 B K)
    (hz : z ∈ edgeCell K w) (hu : z.1 + u ∈ interior B)
    (hr : ∀ v, marked K v → z ∉ edgeCell K v) (hf : IsOutwardNormal K z f) :
    f (0,diagonal w) ≤ 0 ∧ (f (0,diagonal w) = 0 → f (u,0) < 0) := by
  obtain ⟨a,ha,hdiag,_⟩ := three_forms f w
  obtain ⟨hz0,i,s,t,x,hs,ht,hx,hz'⟩ := hz
  obtain ⟨hle,hb⟩ := three_bound h hf ha hs ht hx hz'
  obtain ⟨hn,he⟩ := three_algebra hs hb
  rw [hdiag]
  refine ⟨hn,fun hh => ?_⟩
  rcases he hh with h0 | hp
  · exact horizontal_zero h hf hu ha h0
  let v := flipAt w i
  apply three_horizontal h hf hu
  · intro b hb'
    obtain ⟨y,hy,hp'⟩ := three_touch h v i b hb'
    have ht' := (three_shape hp w y).2 hp'
    exact ⟨y,hy,by rw [ha z.2,ha y]; linarith⟩
  · by_contra! h0
    have hv : marked K v := by
      refine ⟨i,?_⟩
      rintro ⟨b,y⟩ hy
      apply (three_shape hp w y).1.mp
      have hh' : f (b,y) ≤ f (z.1,z.2) := hf.2.2 _ hy
      have heq (b : Euc d) : f (b,cubeCorner w) = f (0,cubeCorner w) := by
        have ht : ((b,cubeCorner w) : Prism d) = (b,0) + ((0,cubeCorner w) : Prism d) := by simp
        rw [ht,map_add,h0,zero_add]
      rw [ha y,ha z.2,heq b,heq z.1] at hh'
      linarith
    apply hr v hv
    refine ⟨hz0,i,1/2,t,x,⟨by norm_num,le_rfl⟩,ht,hx,?_⟩
    simpa only [v,flip_edge_mid,hp.1] using hz'

private theorem three_patch {G : Set (Euc d)} (h : faceHyp 1 B K)
    (hc : IsCompact G) (hg : ∀ b ∈ G, b + u ∈ interior B) :
    (∀ w : Word 3, marked K w → ∃ V : Prism d,
      ∀ z ∈ edgeCell K w, z.1 ∈ G → Illuminates K V z) ∧
    (∀ w : Word 3, ¬ marked K w → ∀ X : Set (Prism d),
      IsCompact X → X ⊆ edgeCell K w → (∀ z ∈ X, z.1 ∈ G) →
      (∀ z ∈ X, ∀ v, marked K v → z ∉ edgeCell K v) →
      ∃ V : Prism d, ∀ z ∈ X, Illuminates K V z) := by
  constructor
  · rintro w ⟨j,he⟩
    let X := edgeCell K w ∩ Prod.fst ⁻¹' G
    have hx : IsCompact X := (three_closed h.2.1 w).inter_right
      (hc.isClosed.preimage continuous_fst)
    have hv : ((0,cutSign w j) : Prism d) ≠ 0 := by
      intro hh
      have ht := congrArg (fun v : Prism d => v.2 j) hh
      cases hw : w j <;> norm_num [cutSign,diagonal,signedVertex,hw] at ht
    obtain ⟨V,hV⟩ := compact_tilt (u := (u,0)) h.2.1 hx
      (fun _ hz => hz.1.1) hv (fun _ hz _ hf =>
        tilt_marked h he hz.1 (hg _ hz.2) hf)
    exact ⟨V,fun z hz hz' => hV z ⟨hz,hz'⟩⟩
  · intro w _ X hX hx hg' hr
    have hv : ((0,diagonal w) : Prism d) ≠ 0 := by
      intro hh
      have ht := congrArg (fun v : Prism d => v.2 0) hh
      cases hw : w 0 <;> norm_num [diagonal,signedVertex,hw] at ht
    exact compact_tilt (u := (u,0)) h.2.1 hX (fun _ hz => (hx hz).1)
      hv (fun z hz _ hf => tilt_ordinary h (hx hz)
        (hg _ (hg' z hz)) (hr z hz) hf)

theorem three_group {G : Set (Euc d)} (h : faceHyp 1 B K)
    (hc : IsCompact G) (hg : ∀ b ∈ G, b + u ∈ interior B) :
    ∃ L : Word 3 → Prism d, ∀ z ∈ frontier K, z.1 ∈ G → ∃ w, Illuminates K (L w) z := by
  obtain ⟨he,hr⟩ := three_patch h hc hg
  exact three_group_assemble (fun _ hz => three_cover h hz) he hr (three_closed h.2.1) hc

/-- Product bound in the exceptional three-dimensional fiber. -/
theorem three_prism (hd : 1 ≤ d) (h : faceHyp 1 B K) :
    illuminationNumber K ≤ 2^3 * illuminationNumber B := by
  obtain ⟨U,G,hU,hg,hG⟩ := compact_base hd h.1
  exact three_assemble h hU hg (fun _ hz => three_cover h hz)
    (fun _ hu => (three_patch h (hG _ hu).1 (hG _ hu).2.2).1)
    (fun _ hu => (three_patch h (hG _ hu).1 (hG _ hu).2.2).2)
    (three_closed h.2.1) (fun _ hu => (hG _ hu).1)

end NearCube
