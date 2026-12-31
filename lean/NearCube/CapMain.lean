-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LightMin
public import NearCube.SlabExact
public import NearCube.SlabSignsExist
public import NearCube.FrameCap
public import NearCube.CapEntropy

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {p : ℝ}

theorem cap_witness (hn : 10^10 ≤ n) (hp : capRange p) :
    ∃ F ∈ symmetricLevel n p, box 0 (1-2*p) ⊆ F ∧ F ⊆ Q n ∧
      (omissions F).card ≤ 8 * capCount n p ∧ deficit F ≤ 8 * capCount n p := by
  obtain ⟨w,hw,hl⟩ := light_minimum hn hp
  obtain ⟨S,hs⟩ := signs_exist hw
  obtain ⟨hF,ho⟩ := slab_exact hw hs hp
  have hb : 0 < 1-2*p := by linarith [(cap_interval hp).2.1]
  obtain ⟨_,_,hi,hq⟩ := slab_body hw hs hb (cap_interval hp).2.2.le
  exact ⟨_,hF,hi,hq,ho.trans (Nat.mul_le_mul_left _ hl),
    (slab_cost (by omega) hw hs hp).trans (Nat.mul_le_mul_left _ hl)⟩

theorem cap_lower_all : ∀ᶠ n : ℕ in atTop, ∀ p, capRange p →
    ∀ K ∈ concentricLevel n p, capCount n p ≤ 8 * deficit K := by
  filter_upwards [cap_lower_small,eventually_gt_atTop (0:ℕ)] with n h hn
  intro p hp K hK
  rcases le_or_gt (deficit K:ℝ) ((2:ℝ)^((605/1000:ℝ)*n)) with he | he
  · exact h p hp K hK he
  have hl : capCount n p < deficit K := by
    exact_mod_cast (cap_entropy hn hp.1 hp.2).trans_lt he
  omega

/-- Theorem 6.4. The dimension threshold precedes the choice of p.
Both bounds are written in natural numbers, clearing the denominator eight. -/
theorem caps : ∀ᶠ n : ℕ in atTop, ∀ p, capRange p →
    capConclusion (symmetricLevel n p) p ∧ capConclusion (distanceLevel n p) p ∧
      capConclusion (concentricLevel n p) p := by
  filter_upwards [cap_lower_all,eventually_ge_atTop (10^10:ℕ)] with n hlo hn
  intro p hp
  obtain ⟨F,hF,_,_,_,hcost⟩ := cap_witness hn hp
  have h1 := symmetric_level_sub (n := n) hp
  have h2 := distance_level_sub (show 0 < n by omega) hp
  have h (C : Set (Set (Euc n))) (hC : F ∈ C) (hs : C ⊆ concentricLevel n p) :
      capConclusion C p := by
    have hmem : leastDeficit C ∈ deficit '' C :=
      Nat.sInf_mem (show (deficit '' C).Nonempty from ⟨_,mem_image_of_mem deficit hC⟩)
    obtain ⟨K,hK,hk⟩ := hmem
    refine ⟨⟨F,hC⟩,⟨K,hK,hk⟩,?_,?_⟩
    · rw [← hk]
      exact hlo p hp K (hs hK)
    · have hle : leastDeficit C ≤ deficit F :=
        Nat.sInf_le (s := deficit '' C) (mem_image_of_mem deficit hC)
      exact hle.trans hcost
  exact ⟨h _ hF (h1.trans h2),h _ (h1 hF) h2,h _ (h2 (h1 hF)) (Subset.refl _)⟩

end NearCube
