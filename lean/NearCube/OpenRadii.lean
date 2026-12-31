-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenServe
public import NearCube.OpenGapMin

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {A : Finset (Word m)} {F : Set (Euc m)}
  {ρ δ : ℝ} {p q : Fin m}
  {v u c : Word m} {i j k : Fin m} {z : Euc m}

def contactRadii (F : Set (Euc m)) (v : Word m) (r : Coords m) : Prop :=
  ∀ i, 0 < r i ∧ (∃ x ∈ F, edgePoint v i x ∧ r i = edgeGap v x i) ∧
    ∀ x ∈ F, edgePoint v i x → r i ≤ edgeGap v x i

theorem get_radii (hc : IsCompact F) (he : meetsOpenEdges F)
    (ho : F ⊆ unitCube m) (hv : cubeCorner v ∉ F) :
    ∃ r, contactRadii F v r := by
  choose y hy hpt hpos _ hmin using edge_nearest hc he ho hv
  exact ⟨fun k => edgeGap v (y k) k,fun k => ⟨hpos k,⟨y k,hy k,hpt k,rfl⟩,hmin k⟩⟩

theorem radii_bound (ho : F ⊆ unitCube m) {a r : Coords m} (hr : contactRadii F v r)
    (hz : z ∈ F) (hc : edgePoint v i z) (hb : below F z a) (hp : prefers a v)
    (j : Fin m) : |a i| * r i ≤ |a j| * r j := by
  obtain ⟨x,hx,he,he'⟩ := (hr j).2.1
  have ht := open_loss_bound ho hb hp hx he
  rw [preferred_edge_loss (ho hz) hp hc,← he'] at ht
  exact (mul_le_mul_of_nonneg_left ((hr i).2.2 z hz hc) (abs_nonneg _)).trans ht

theorem radii_agrees (ho : F ⊆ unitCube m) (hv : cubeCorner v ∉ F)
    (hz : z ∈ F) (hc : ∀ k, k ≠ i → z k = cubeCorner v k) :
    trialAgrees (flipAt v i) z ∧ (trialAgrees v z → edgePoint v i z) := by
  have hn : z i ≠ cubeCorner v i := by
    intro he
    have h : z = cubeCorner v := by
      ext k
      by_cases hk : k = i
      · rw [hk,he]
      exact hc k hk
    exact hv (h ▸ hz)
  have hag (k : Fin m) (hk : k ≠ i) :
      (z k = 0 → flipAt v i k = false) ∧ (z k = 1 → flipAt v i k = true) := by
    cases h : v k <;> simp [hc k hk,cubeCorner,flipAt,hk,h]
  constructor
  · intro k
    by_cases hk : k = i
    · subst k
      cases h : v i <;> simp [cubeCorner,flipAt,h] at hn ⊢ <;> simp [hn]
    exact hag k hk
  intro ha
  refine ⟨⟨?_,?_⟩,hc⟩
  · apply lt_of_le_of_ne (ho hz i).1
    intro h
    exact hn (by simp [cubeCorner,(ha i).1 h.symm,h.symm])
  · apply lt_of_le_of_ne (ho hz i).2
    intro h
    exact hn (by simp [cubeCorner,(ha i).2 h,h])

theorem radii_pair {r w a : Coords m} (hr : 0 < r j) (hw : 0 < w j)
    (hh : w i * r j ≤ w j * r i) (ht : |a i| * r i ≤ |a j| * r j) :
    |a i| * w i ≤ |a j| * w j := by
  apply le_of_mul_le_mul_right _ hr
  calc
    |a i| * w i * r j = |a i| * (w i * r j) := by ring
    _ ≤ |a i| * (w j * r i) := mul_le_mul_of_nonneg_left hh (abs_nonneg _)
    _ = |a i| * r i * w j := by ring
    _ ≤ |a j| * r j * w j := mul_le_mul_of_nonneg_right ht hw.le
    _ = _ := by ring

theorem square_order (h : p ≠ q) {r s : Coords m} (hr : ∀ k, 0 < r k) (hρ : 0 < ρ) :
    ∃ i j : Fin m, ∃ w : Coords m,
      ((i = p ∧ j = q) ∨ (i = q ∧ j = p)) ∧ i ≠ j ∧
      (∀ k, 0 < w k) ∧ 1 ≤ w i ∧ 1 ≤ w j ∧
      (∀ k, k ≠ i → k ≠ j → w k ≤ ρ) ∧
      w i * r j ≤ w j * r i ∧ w j * s i ≤ w i * s j := by
  let a := min (r p) (r q)
  have ha : 0 < a := lt_min (hr p) (hr q)
  let w := fun k => if k = p ∨ k = q then r k / a else ρ
  have hp : w p = r p / a := by simp [w]
  have hq : w q = r q / a := by simp [w]
  have hp' : 1 ≤ w p := by rw [hp,le_div_iff₀ ha,one_mul]; exact min_le_left _ _
  have hq' : 1 ≤ w q := by rw [hq,le_div_iff₀ ha,one_mul]; exact min_le_right _ _
  have hw (k) : 0 < w k := by unfold w; split; exact div_pos (hr _) ha; exact hρ
  rcases le_total (w q * s p) (w p * s q) with h1|h1
  · exact ⟨p,q,w,Or.inl ⟨rfl,rfl⟩,h,hw,hp',hq',fun k hk hk' => by simp [w,hk,hk'],
      by rw [hp,hq]; exact le_of_eq (by ring),h1⟩
  exact ⟨q,p,w,Or.inr ⟨rfl,rfl⟩,h.symm,hw,hq',hp',fun k hk hk' => by simp [w,hk,hk'],
    by rw [hp,hq]; exact le_of_eq (by ring),h1⟩

end NearCube
