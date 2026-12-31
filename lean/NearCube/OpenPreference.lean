-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenGap
public import NearCube.OpenClose
public import NearCube.OpenPin
public import NearCube.OpenPair
public import NearCube.OpenSign
public import NearCube.OpenZero

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {F : Set (Euc m)} {x z : Euc m} {a : Coords m} {v w : Word m}
  {i : Fin m}

theorem edge_gap_lt (hx : edgePoint v i x) : edgeGap v x i < 1 := by
  cases h : v i <;> simp [edgeGap,cubeCorner,h,abs_lt] <;> constructor <;>
    linarith [hx.1.1,hx.1.2]

theorem open_loss_bound (ho : F ⊆ unitCube m) (hb : below F z a)
    (hp : prefers a v) (hx : x ∈ F) (he : edgePoint v i x) :
    loss a z ≤ |a i| * edgeGap v x i := by
  rw [← preferred_edge_loss (ho hx) hp he,loss_eq,loss_eq]
  exact sub_le_sub_left (hb x hx) _

theorem open_loss_strict (ho : F ⊆ unitCube m) (he : meetsOpenEdges F) (hb : below F z a)
    (hp : prefers a v) (hl : 0 < loss a z) (i : Fin m) : loss a z < |a i| := by
  obtain ⟨x,hx,h1,h2⟩ := he v i
  have hedge : edgePoint v i x := ⟨h1,h2⟩
  have hu := open_loss_bound ho hb hp hx hedge
  have ha : 0 < |a i| := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ edgeGap v x i from abs_nonneg _)]
  exact hu.trans_lt (mul_lt_of_lt_one_right ha (edge_gap_lt hedge))

theorem open_preference (ho : F ⊆ unitCube m) (he : meetsOpenEdges F) (hz : z ∈ unitCube m)
    (hp : hasPreference F z v) :
    cubeCorner v ∉ F ∧ (∑ i, edgeGap v z i) < 1 ∧ trialAgrees v z := by
  obtain ⟨a,hb,hl,hv⟩ := hp
  refine ⟨?_,open_close hz hv hl (open_loss_strict ho he hb hv hl) (preferred_loss hz hv)⟩
  intro hc
  have h0 : loss a (cubeCorner v) = 0 := by
    rw [preferred_loss (ho hc) hv]
    simp [edgeGap]
  rw [loss_eq] at h0 hl
  linarith [hb _ hc]

theorem open_two (ho : F ⊆ unitCube m) (he : meetsOpenEdges F) (hz : z ∈ unitCube m)
    (hv : hasPreference F z v) (hw : hasPreference F z w) (hne : v ≠ w) :
    ∃ i, w = flipAt v i ∧ z ∈ F ∧ edgePoint v i z ∧
      ∀ x ∈ F, edgePoint v i x → z = x := by
  obtain ⟨i,rfl⟩ := open_pair hz (open_preference ho he hz hv).2.1
    (open_preference ho he hz hw).2.1 hne
  obtain ⟨a,ha,hl,hp⟩ := hv
  obtain ⟨b,hb,hl',hp'⟩ := hw
  have hh (x : Euc m) (hx : x ∈ F) (hc : edgePoint v i x) : z = x := by
    apply open_pin (a := a) (b := b) hz (ho hx) hc
      (fun j => hl.trans (open_loss_strict ho he ha hp hl j))
      (fun j => hl'.trans (open_loss_strict ho he hb hp' hl' j))
    · rw [← preferred_loss hz hp]
      exact open_loss_bound ho ha hp hx hc
    · rw [← preferred_loss hz hp']
      exact open_loss_bound ho hb hp' hx (edge_point_flip hc)
  obtain ⟨x,hx,hx1,hx2⟩ := he v i
  have hc : edgePoint v i x := ⟨hx1,hx2⟩
  have hzx := hh x hx hc
  exact ⟨i,rfl,hzx.symm ▸ hx,hzx.symm ▸ hc,hh⟩

end NearCube
