-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TransitionLayer
public import NearCube.CodeFamily

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

theorem sep_max_le (hs : B ⊆ S) (hb : separated 2 B) : B.card ≤ maxSeparated 2 S :=
  Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hb⟩)

theorem far_count (hn : 1 ≤ n) (hs : B ⊆ S) (hb : separated 2 B)
    (hmax : B.card = maxSeparated 2 S) (c : Word n) :
    (S.filter fun v => 2 < hammingDist v c).card ≤ 2 * (B \ flipSet c).card := by
  let V := S.filter fun v => 2 < hammingDist v c
  obtain ⟨X,hX,hx,he⟩ := independent_subset (le_refl (maxSeparated 2 V))
  have hf (v) (hv : v ∈ X) : 2 < hammingDist v c := (Finset.mem_filter.mp (hX hv)).2
  have hj : separated 2 ((B ∩ flipSet c) ∪ X) := by
    apply join_sep (sub_sep hb Finset.inter_subset_left) hx
    intro v hv i hi
    have hu := hammingDist_triangle (flipAt v i) v c
    rw [hammingDist_comm (flipAt v i) v,hamming_flip,flip_exact_one.mp (Finset.mem_inter.mp hv).2] at hu
    exact (hf _ hi).not_ge hu
  have hd : Disjoint (B ∩ flipSet c) X := by
    apply Finset.disjoint_left.mpr
    intro v hv hi
    have := flip_exact_one.mp (Finset.mem_inter.mp hv).2
    have := hf _ hi
    omega
  have hu := sep_max_le (Finset.union_subset (Finset.inter_subset_left.trans hs)
    (hX.trans (Finset.filter_subset _ _))) hj
  rw [Finset.card_union_of_disjoint hd,← hmax,he] at hu
  have hh := Finset.card_inter_add_card_sdiff B (flipSet c)
  exact (independence_bounds hn V).1.trans (Nat.mul_le_mul_left _ (by omega))

theorem exchange_candidates (hn : 1 ≤ n) (hs : B ⊆ S) (hb : separated 2 B)
    (hmax : B.card = maxSeparated 2 S) (c : Word n) :
    ∃ E ⊆ S, S.card ≤ n+1+6*(B \ flipSet c).card+E.card ∧
      ∀ x ∈ E, hammingDist x c = 2 ∧ x ∉ B ∧ ∀ v ∈ B \ flipSet c, x ∉ flipSet v := by
  let C := B \ flipSet c
  let D := S.filter fun v => 2 < hammingDist v c
  let f := fun v : Word n => (flipSet v).filter fun x => hammingDist x c = 2
  let R := C.biUnion f
  let E := S.filter fun x => hammingDist x c = 2 ∧ x ∉ B ∧ ∀ v ∈ C, x ∉ flipSet v
  refine ⟨E,Finset.filter_subset _ _,?_,fun x h => (Finset.mem_filter.mp h).2⟩
  have hr : R.card ≤ C.card * 3 := by
    apply Finset.card_biUnion_le.trans
    simpa using (Finset.sum_le_sum (s := C) (f := fun v => (f v).card)
      (g := fun _ => 3) (fun v hv => triple_coverage (Finset.mem_sdiff.mp hv).2))
  have hd : D.card ≤ 2*C.card := far_count hn hs hb hmax c
  have hsub : S ⊆ codeBall c ∪ (D ∪ (C ∪ (R ∪ E))) := by
    intro x hx
    by_cases h1 : hammingDist x c ≤ 1
    · exact Finset.mem_union_left _ (in_code_ball.mpr (by rwa [hammingDist_comm]))
    apply Finset.mem_union_right
    by_cases h2 : 2 < hammingDist x c
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h2⟩)
    have he : hammingDist x c = 2 := by omega
    apply Finset.mem_union_right
    by_cases h3 : x ∈ B
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h3,by rw [flip_exact_one,he]; decide⟩)
    apply Finset.mem_union_right
    by_cases h4 : ∀ v ∈ C, x ∉ flipSet v
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,he,h3,h4⟩)
    push Not at h4
    obtain ⟨v,hv,h'⟩ := h4
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨h',he⟩⟩)
  have hl := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [code_ball_card] at hl
  have := Finset.card_union_le D (C ∪ (R ∪ E))
  have := Finset.card_union_le C (R ∪ E)
  have := Finset.card_union_le R E
  change S.card ≤ n+1+6*C.card+E.card
  omega

end NearCube
