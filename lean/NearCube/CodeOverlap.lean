-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {α β : Type} [DecidableEq α] [DecidableEq β] {N : α → Finset β} {H : Finset α}

def conflicts (N : α → Finset β) (H : Finset α) (v : α) : Finset α :=
  H.filter fun u => u ≠ v ∧ (N u ∩ N v).Nonempty

def conflictSum (N : α → Finset β) (H : Finset α) : ℕ :=
  ∑ v ∈ H, (conflicts N H v).card

theorem conflict_insert (N : α → Finset β) {v : α} (hv : v ∉ H) :
    conflictSum N (insert v H) = conflictSum N H + 2*(conflicts N H v).card := by
  have he : conflicts N (insert v H) v = conflicts N H v := by
    ext x; by_cases h : x = v <;> simp [conflicts,h]
  have hs (u) (hu : u ∈ H) : (conflicts N (insert v H) u).card =
      (conflicts N H u).card + (if u ∈ conflicts N H v then 1 else 0) := by
    have hne : u ≠ v := by rintro rfl; contradiction
    have hn : v ∉ conflicts N H u := by simp [conflicts,hv]
    have hx : (v ≠ u ∧ (N v ∩ N u).Nonempty) ↔ u ∈ conflicts N H v := by
      simp [conflicts,hu,hne,hne.symm,Finset.inter_comm (N v)]
    unfold conflicts at hx hn ⊢
    rw [Finset.filter_insert]
    split
    · rename_i h
      rw [Finset.card_insert_of_notMem hn,if_pos (hx.mp h)]
    rename_i h
    rw [if_neg (mt hx.mpr h),add_zero]
  have hf : H.filter (fun u => u ∈ conflicts N H v) = conflicts N H v := by
    ext u
    simp [conflicts]
  rw [conflictSum,Finset.sum_insert hv,he,
    Finset.sum_congr rfl hs,Finset.sum_add_distrib,← Finset.sum_filter,hf]
  simp only [conflictSum,Finset.sum_const,smul_eq_mul,mul_one]
  omega

theorem overlap_mass (N : α → Finset β)
    (h2 : ∀ u v, u ≠ v → (N u ∩ N v).card ≤ 2) (H : Finset α) :
    ∑ v ∈ H, (N v).card ≤ (H.biUnion N).card + conflictSum N H := by
  induction H using Finset.induction_on with
  | empty => simp [conflictSum]
  | @insert v H hv ih =>
    have hh : N v ∩ H.biUnion N ⊆ (conflicts N H v).biUnion (fun u => N u ∩ N v) := by
      intro b hb
      obtain ⟨h1,h2'⟩ := Finset.mem_inter.mp hb
      obtain ⟨u,hu,h3⟩ := Finset.mem_biUnion.mp h2'
      have hne : u ≠ v := by rintro rfl; contradiction
      have h4 := Finset.mem_inter.mpr ⟨h3,h1⟩
      exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,hne,⟨b,h4⟩⟩,h4⟩
    have hl : (N v ∩ H.biUnion N).card ≤ 2*(conflicts N H v).card := by
      apply (Finset.card_le_card hh).trans
      apply Finset.card_biUnion_le.trans
      rw [mul_comm,← smul_eq_mul,← Finset.sum_const]
      exact Finset.sum_le_sum fun u hu => h2 u v (Finset.mem_filter.mp hu).2.1
    rw [Finset.sum_insert hv,Finset.biUnion_insert,conflict_insert N hv]
    have := Finset.card_union_add_card_inter (N v) (H.biUnion N)
    omega

theorem conflict_max (N : α → Finset β) (H : Finset α) :
    conflictSum N H ≤ H.card * (H.card - 1) := by
  rw [conflictSum,← smul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun v hv => ?_
  have h : conflicts N H v ⊆ H.erase v := fun u hu =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hu).2.1,(Finset.mem_filter.mp hu).1⟩
  simpa [Finset.card_erase_of_mem hv] using Finset.card_le_card h

end NearCube
