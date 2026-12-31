-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenFiber

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n : ℕ} {K : Set (Euc n × Euc m)} {A : Finset (Word n × Word m)}
  {p : Euc n} {z : Euc m} {b : Word n} {v u : Word m}
  {D : Word n → Word m → Euc m}

def pairedList (A : Finset (Word n × Word m)) (D : Word n → Word m → Euc m) :
    Finset (Euc n × Euc m) :=
  Aᶜ.image fun bv => (diagonal bv.1, D bv.1 bv.2)

theorem paired_size (A : Finset (Word n × Word m)) (D : Word n → Word m → Euc m) :
    (pairedList A D).card + A.card ≤ 2^(n+m) := by
  unfold pairedList
  apply le_trans (Nat.add_le_add Finset.card_image_le (le_refl _))
  rw [Finset.card_compl_add_card]
  simp [Word,pow_add]

theorem paired_member (D : Word n → Word m → Euc m) (hv : v ∉ fiberOmissions A b) :
    (diagonal b,D b v) ∈ pairedList A D := by
  have h : (b,v) ∈ Aᶜ := by simpa [fiberOmissions] using hv
  exact Finset.mem_image_of_mem (fun bv => (diagonal bv.1,D bv.1 bv.2)) h

theorem paired_label (hi : productIndependent A) (hp : ∀ b : Word n, p ≠ cubeCorner b)
    (v : Word m) : ∃ b, trialAgrees b p ∧ v ∉ fiberOmissions A b := by
  obtain ⟨b,hb⟩ := agrees_exists p
  by_cases hv : v ∈ fiberOmissions A b
  · have hn : ∃ i, p i ≠ cubeCorner b i := by
      by_contra! hh
      exact hp b (by ext i; exact hh i)
    obtain ⟨i,hi'⟩ := hn
    have ht := independent_flip (hi.2 v) (v := b)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩) i
    exact ⟨_,agrees_flip hb (i := i) (abs_pos.mpr (sub_ne_zero.mpr hi')),
      fun h => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩)⟩
  exact ⟨b,hb,hv⟩

theorem paired_single (hm : 3 ≤ m) (hi : productIndependent A)
    (hD : ∀ b, positiveList (sliceAt K (cubeCorner b)) (fiberOmissions A b) (D b))
    (hp : ∀ b : Word n, p ≠ cubeCorner b) (hf : IsConvexBody (sliceAt K p))
    (ho : sliceAt K p ⊆ unitCube m) (he : meetsOpenEdges (sliceAt K p))
    (hz : z ∈ sliceAt K p)
    (hu : ∀ v u, hasPreference (sliceAt K p) z v → hasPreference (sliceAt K p) z u → v = u) :
    ∃ b, trialAgrees b p ∧ ∃ v ∉ fiberOmissions A b, Illuminates (sliceAt K p) (D b v) z := by
  have hv : ∃ v, trialAgrees v z ∧ ∀ w, hasPreference (sliceAt K p) z w → w = v := by
    by_cases hx : ∃ v, hasPreference (sliceAt K p) z v
    · obtain ⟨v,hv⟩ := hx
      exact ⟨v,(open_preference ho he (ho hz) hv).2.2,fun w hw => hu w v hw hv⟩
    obtain ⟨w,hw⟩ := agrees_exists z
    exact ⟨w,hw,fun v hh => (hx ⟨v,hh⟩).elim⟩
  obtain ⟨v,hv,hv'⟩ := hv
  obtain ⟨b,hb,hbv⟩ := paired_label hi hp v
  have hd := (hD b).1 v
  exact ⟨b,hb,v,hbv,serves_light hf hz (points_ne (by omega) hd)
    (serves_unique (ho hz) hd hv hv')⟩

end NearCube
