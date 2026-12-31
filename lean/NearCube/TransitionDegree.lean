-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FrameFour
public import NearCube.TransitionPair

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

def crowded (S : Finset (Word n)) (k m : ℕ) : Prop :=
  ∀ B ⊆ S, separated 2 B → k < B.card → ∃ c, n-m < (B ∩ flipSet c).card

theorem into_count (c : Word n) (B : Finset (Word n)) :
    (flipsInto c B).card = (B ∩ flipSet c).card := by
  rw [← Finset.card_image_of_injective _ (flip_bit_inj c)]
  congr 1
  ext v
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2,
      Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  intro h
  obtain ⟨hv,h'⟩ := Finset.mem_inter.mp h
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h'
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hv⟩,rfl⟩

theorem other_count (B : Finset (Word n)) (h : w ≠ c) :
    (B ∩ flipSet w).card ≤ (B \ flipSet c).card + 2 := by
  have hs : B ∩ flipSet w ⊆ (B \ flipSet c) ∪ (flipSet w ∩ flipSet c) := by
    intro v hv
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hv
    by_cases hc : v ∈ flipSet c
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h2,hc⟩)
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h1,hc⟩)
  exact ((Finset.card_le_card hs).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_left (flip_two w c h) _)

theorem degree_peak (hc : crowded S k m) (hs : B ⊆ S) (hb : separated 2 B)
    (hk : k < B.card) (hd : (B \ flipSet c).card + 2 ≤ n-m) :
    n-m < (B ∩ flipSet c).card := by
  obtain ⟨w,hw⟩ := hc B hs hb hk
  by_cases he : w = c
  · rwa [← he]
  exact (hw.not_ge ((other_count B he).trans hd)).elim

theorem crowded_center (hc : crowded S k m) (hs : B ⊆ S) (hb : separated 2 B)
    (hk : k < B.card) (hkn : k < n) (hn : 2*m+2 ≤ n)
    (hle : n-m < (B ∩ flipSet c).card) : (B \ flipSet c).card < m := by
  by_contra! hu
  obtain ⟨X,hX,hx⟩ := Finset.exists_subset_card_eq hu
  obtain ⟨Y,hY,hy⟩ := Finset.exists_subset_card_eq (Nat.sub_le_sub_right (le_refl n) m |>.trans hle.le)
  have hy' : Y ⊆ flipSet c := hY.trans Finset.inter_subset_right
  have hx' (w) (hw : w ∈ X) : w ∉ flipSet c := (Finset.mem_sdiff.mp (hX hw)).2
  have hd := Finset.disjoint_left.mpr (show ∀ ⦃w⦄, w ∈ X → w ∉ Y from
    fun w hw h => hx' w hw (hy' h))
  have hsub : X ∪ Y ⊆ B := Finset.union_subset (hX.trans Finset.sdiff_subset)
    (hY.trans Finset.inter_subset_left)
  have hno : (X ∪ Y) \ flipSet c ⊆ X := by
    intro w hw
    obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp hw
    exact (Finset.mem_union.mp hw).resolve_right (fun h => hn (hy' h))
  have ht : (X ∪ Y) ∩ flipSet c ⊆ Y := by
    intro w hw
    obtain ⟨hw,hn⟩ := Finset.mem_inter.mp hw
    exact (Finset.mem_union.mp hw).resolve_left (fun h => hx' w h hn)
  have hdg := degree_peak (c := c) hc (hsub.trans hs)
    (fun v hv w hw => hb v (hsub hv) w (hsub hw))
    (by rw [Finset.card_union_of_disjoint hd]; omega)
    (by have := Finset.card_le_card hno; omega)
  have := Finset.card_le_card ht
  omega

theorem crowded_gap (hc : crowded S k m) (hs : B ⊆ S) (hb : separated 2 B)
    (hk : k < B.card) (hkn : k < n) (hn : 2*m+2 ≤ n)
    (hd : (B \ flipSet c).card + 2 ≤ n-m) : (B \ flipSet c).card < m :=
  crowded_center hc hs hb hk hkn hn (degree_peak hc hs hb hk hd)

theorem crowded_of_loss (hn : 1 ≤ n) (hK : IsConvexBody K) (ho : K ⊆ unitCube n)
    (hl : smallLoss K (n-m)) : crowded (absent K) (deficit K) m := by
  intro B hs hb hk
  by_contra! h
  have hu := frame_service hn hK ho hl hs hb (fun w _ => by rw [into_count]; exact h w)
  unfold deficit at hk
  omega

end NearCube
