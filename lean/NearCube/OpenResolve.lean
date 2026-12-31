-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenRadii
public import NearCube.OpenThird
public import NearCube.OpenTube
public import NearCube.OpenConfig

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {A : Finset (Word m)} {F : Set (Euc m)}
  {ρ δ : ℝ} {p q : Fin m} {P : Word m → OpenPlan m} {π : Word m → Fin m}
  {v u c : Word m} {i j k : Fin m} {z : Euc m}

theorem square_light (hm : 3 ≤ m) (hF : IsConvexBody F) (ho : F ⊆ unitCube m)
    (he : meetsOpenEdges F) (hv : cubeCorner v ∉ F)
    {r w : Coords m} (hr : contactRadii F v r) (hw : ∀ k, 0 < w k)
    (hij : i ≠ j) (hratio : w i * r j ≤ w j * r i)
    (hz : z ∈ F) (hc : ∀ k, k ≠ i → z k = cubeCorner v k) :
    Illuminates F (inwardAt (flipAt v i) w) z := by
  obtain ⟨hag,hpt⟩ := radii_agrees ho hv hz hc
  have hd : pointsIn (flipAt v i) (inwardAt (flipAt v i) w) := ⟨_,hw,rfl⟩
  refine serves_light hF hz (points_ne (by omega) hd)
    (serves_of_agrees (ho hz) hd hag ?_)
  intro a hb hl u hu hne
  have ha := (open_preference ho he (ho hz) (v := u) ⟨a,hb,hl,hu⟩).2.2
  have huv := (agrees_on_edge ha hc).resolve_right hne
  subst u
  exact open_third hm hu hw (fun k => hl.trans (open_loss_strict ho he hb hu hl k))
    hij (radii_pair (hr j).1 (hw j) hratio (radii_bound ho hr hz (hpt ha) hb hu j))

theorem square_event (hm : 3 ≤ m) (hF : IsConvexBody F) (ho : F ⊆ unitCube m)
    (he : meetsOpenEdges F) (ha : A ⊆ absent F) (h : p ≠ q) (hρ : 0 < ρ)
    (v : Word m) :
    ∃ b : OpenPlan m, ∀ᶠ δ : ℝ in 𝓝[>] 0,
      activeStar A F v → b.valid p q F v ρ δ := by
  by_cases hs : activeStar A F v
  case neg =>
    exact ⟨⟨p,q,fun _ => 1⟩,Eventually.of_forall fun _ hh => (hs hh).elim⟩
  let y := flipAt (flipAt v p) q
  have hy : y ∈ A := (hs.1.2 p).2.2 q h.symm
  have hmiss : cubeCorner y ∉ F := (Finset.mem_filter.mp (ha hy)).2
  obtain ⟨r,hr⟩ := get_radii hF.isCompact he ho hs.2
  obtain ⟨s,hs'⟩ := get_radii hF.isCompact he ho hmiss
  obtain ⟨i,j,w,hord,hij,hw,hi,hj,hsmall,hrat,hsrat⟩ :=
    square_order (r := r) (s := s) h (fun k => (hr k).1) hρ
  have hy' : flipAt (flipAt v i) j = y := by
    rcases hord with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    exact flips_commute v hij
  have hup : flipAt y j = flipAt v i := by rw [← hy',flip_twice]
  have hlight (z) (hz : z ∈ F) (hc : ∀ k, k ≠ j → z k = cubeCorner y k) :
      Illuminates F (inwardAt (flipAt v i) w) z := by
    rw [← hup]
    exact square_light hm hF ho he hmiss hs' hw hij.symm hsrat hz hc
  refine ⟨⟨i,j,w⟩,?_⟩
  filter_upwards [edge_tube hF.isCompact hlight] with δ hδ
  intro _
  refine ⟨hord,hw,hi,hj,hsmall,fun z hz hc =>
    square_light hm hF ho he hs.2 hr hw hij hrat hz hc.2,?_⟩
  change ∀ z ∈ F, (∀ k, k ≠ j → edgeGap (flipAt (flipAt v i) j) z k ≤ δ) →
    Illuminates F (inwardAt (flipAt v i) w) z
  rw [hy']
  exact hδ

theorem configure (hm : 3 ≤ m) (hF : IsConvexBody F) (ho : F ⊆ unitCube m)
    (he : meetsOpenEdges F) (ha : A ⊆ absent F) (hs : separated 2 A)
    (hn : ∀ v ∉ A, hasNeighbor A v) :
    ∃ ρ δ p q P π, Configured A F ρ δ p q P π := by
  obtain ⟨b,hb,hb',hgap⟩ := uniform_corner_gap hF (absent F) (Finset.Subset.refl _)
  let p : Fin m := ⟨0,by omega⟩
  let q : Fin m := ⟨1,by omega⟩
  have hpq : p ≠ q := by simp [p,q]
  have hρ : 0 < b/2 := half_pos hb
  choose P hP using square_event hm hF ho he ha hpq hρ
  have hall := Filter.eventually_all.mpr hP
  have ht : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ b/2 :=
    (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
      ((eventually_le_nhds hρ).filter_mono nhdsWithin_le_nhds)
  obtain ⟨δ,hd,hδ⟩ := (hall.and ht).exists
  obtain ⟨π,hπ⟩ := arrow_choice hm hs hn F P
  exact ⟨b/2,δ,p,q,P,π,hF,ho,he,hm,hs,ha,
    fun v hv => hgap v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩),
    hpq,⟨hδ.1,hδ.2,by linarith⟩,hd,hπ⟩

end NearCube
