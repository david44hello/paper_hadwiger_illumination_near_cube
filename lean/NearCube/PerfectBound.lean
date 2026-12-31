-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PerfectList

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ} {S T P U : Finset (Word m)} {v u w : Word m}
  {i j : Fin m} {c : Bool} {F : Set (Euc m)} {r : Word m → Coords m}
  {x z : Euc m} {a b : Coords m} {δ : ℝ}

variable {V : CutPool m}

def lightLimit (F : Set (Euc m)) (c : Bool) (n : ℕ) : Prop :=
  ∃ D : Finset (Euc m), parityList F c D ∧ D.card ≤ n

theorem limit_illumination {n : ℕ} (hF : openBody F) (h : lightLimit F c n) :
    illuminationNumber F ≤ n := by
  obtain ⟨D,hd,hc⟩ := h
  exact (minLights_le_of_illuminatesSet
    (show IlluminatesSet F D (frontier F) from fun z hz =>
      hd.2 z (hF.1.frontier_subset hz))).trans hc

theorem perfect_size (hm : 3 ≤ m) (ho : Odd m) (hp : perfectPacking P) (c : Bool) (δ : ℝ)
    (hc : V.card ≤ P.card + (P ∩ T).card) :
    (poolLights V ∪ sideLights P c δ).card ≤ 2^(m-1) + 2^(m-1)/(m+1) + (P ∩ T).card := by
  have h1 : (poolLights V).card ≤ V.card := Finset.card_image_le
  have h2 : (sideLights P c δ).card ≤ (colorClass m (!c) \ P).card := Finset.card_image_le
  have h3 : (colorClass m (!c) \ P).card + (byParity P (!c)).card = 2^(m-1) := by
    unfold byParity
    rw [Finset.inter_comm,add_comm,Finset.card_inter_add_card_sdiff,color_card (by omega)]
  have h4 : (byParity P c).card = 2^(m-1)/(m+1) := by
    rw [← perfect_parity hm ho hp c,Nat.mul_div_cancel_left _ (by omega)]
  have := parity_partition P c
  have := Finset.card_union_le (poolLights V) (sideLights P c δ)
  omega

theorem perfect_bound (hm : 3 ≤ m) (ho : Odd m) (hF : openBody F) (hr : edgeRadii F r)
    (hc : colorClass m c ⊆ absent F) (hp : perfectPacking P) :
    lightLimit F c (2^(m-1) + 2^(m-1)/(m+1) + (P ∩ cutBad (absent F) r).card) := by
  obtain ⟨V,hV,hcard⟩ := perfect_pool hm (edge_cut_radii hF hr) P
  obtain ⟨δ,hl⟩ := perfect_light_list hm hF hr hc hp hV
  exact ⟨_,hl,perfect_size hm ho hp c δ hcard⟩

theorem mersenne_size (hk : 2 ≤ k) (h : m+1 = 2^k) : 3 ≤ m ∧ Odd m := by
  cases k with
  | zero => omega
  | succ l =>
    rw [pow_succ] at h
    have hg : 2^1 ≤ (2:ℕ)^l := Nat.pow_le_pow_right (by omega) (by omega)
    exact ⟨by omega,2^l-1,by omega⟩

theorem perfect_general (hk : 2 ≤ k) (h : m+1 = 2^k) (hF : openBody F)
    (hc : colorClass m c ⊆ absent F) (b : Bool)
    (hb : b = true → absent F ⊆ colorClass m c) : lightLimit F c (perfectLimit m b) := by
  obtain ⟨hm,ho⟩ := mersenne_size hk h
  obtain ⟨r,hr⟩ := choose_radii hF
  let T := cutBad (absent F) r
  have ht : oneNeighbor T := cut_bad_separated hm (edge_cut_radii hF hr)
  obtain ⟨P,hp,hcap⟩ := few_perfect h T
  obtain ⟨D,hd,hs⟩ := perfect_bound hm ho hF hr hc hp
  have hT : (m+1)*T.card ≤ if b then 2^(m-1) else 2^m := by
    cases b with
    | true =>
      have hs' : T ⊆ colorClass m (!c) := by
        intro v hv
        let i : Fin m := ⟨0,by omega⟩
        have hv' := in_color.mp (hb rfl ((Finset.mem_filter.mp hv).2.1 i))
        rw [odd_flip] at hv'
        exact in_color.mpr (by rw [← hv']; simp)
      exact odd_parity_bound hm ho ht hs'
    | false =>
      have h1 := perfect_parity_bound hm ho ht c
      have h2 := perfect_parity_bound hm ho ht (!c)
      have he : 2^m = 2 * (2:ℕ)^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
      change (m+1)*T.card ≤ 2^m
      rw [← parity_partition T c,mul_add]
      omega
  refine ⟨D,hd,hs.trans (Nat.add_le_add (le_refl _) ?_)⟩
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  rw [mul_comm,sq,mul_assoc]
  exact (Nat.mul_le_mul_left _ hcap).trans hT

end NearCube
