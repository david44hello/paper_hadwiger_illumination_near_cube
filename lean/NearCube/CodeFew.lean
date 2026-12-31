-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeShared

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {α β : Type} [DecidableEq α] [DecidableEq β] {N : α → Finset β} {H : Finset α}

theorem few_sets {m : ℕ} {U : Finset β} (hs : U.card < (m+1)^2/4)
    (hc : ∀ v ∈ H, (N v).card = m) (hu : ∀ v ∈ H, N v ⊆ U)
    (h2 : ∀ v w, v ≠ w → (N v ∩ N w).card ≤ 2) : 2*H.card ≤ m := by
  by_contra! hh
  obtain ⟨X,hX,he⟩ := Finset.exists_subset_card_eq
    (show m/2+1 ≤ H.card by omega)
  have hsub : X.biUnion N ⊆ U := by
    intro b hb
    obtain ⟨v,hv,hh⟩ := Finset.mem_biUnion.mp hb
    exact hu v (hX hv) hh
  have hl := (overlap_mass N h2 X).trans (Nat.add_le_add (Finset.card_le_card hsub)
    (conflict_max N X))
  rw [Finset.sum_congr rfl (fun v hv => hc v (hX hv)),Finset.sum_const,smul_eq_mul,
    he,Nat.add_sub_cancel] at hl
  let k := m/2
  change (k+1)*m ≤ U.card + (k+1)*k at hl
  have he' : m = 2*k ∨ m = 2*k+1 := by unfold k; omega
  rcases he' with h|h <;> rw [h] at hl hs <;> ring_nf at hl hs <;> omega

theorem choose_few [Nonempty β] {m : ℕ} {U : Finset β} (hm : 1 ≤ m)
    (hs : U.card < (m+1)^2/4)
    (hc : ∀ v ∈ H, (N v).card = m) (hu : ∀ v ∈ H, N v ⊆ U)
    (h2 : ∀ v w, v ≠ w → (N v ∩ N w).card ≤ 2) :
    ∃ B ⊆ U, B.card ≤ U.card / m ∧ ∀ v ∈ H, (N v ∩ B).Nonempty := by
  by_cases h0 : H.card = 0
  · rw [Finset.card_eq_zero.mp h0]
    exact ⟨∅,by simp⟩
  letI : NeZero H.card := ⟨h0⟩
  have hsmall := few_sets hs hc hu h2
  obtain ⟨label,c,hinj,hmax⟩ := round_best (H := H) N
  obtain ⟨f,hf,hgain⟩ := shared_choices hinj
    (N := N) (fun v hv => Finset.card_pos.mp (by rw [hc v hv]; exact hm)) c
  refine ⟨H.image f,Finset.image_subset_iff.mpr (fun v hv => hu v hv (hf v hv)),?_,
    fun v hv => ⟨f v,Finset.mem_inter.mpr ⟨hf v hv,Finset.mem_image_of_mem f hv⟩⟩⟩
  have hsub : H.biUnion N ⊆ U := by
    intro b hb
    obtain ⟨v,hv,hh⟩ := Finset.mem_biUnion.mp hb
    exact hu v hv hh
  have hl := (overlap_mass N h2 H).trans (Nat.add_le_add (Finset.card_le_card hsub) hmax)
  rw [Finset.sum_congr rfl hc,Finset.sum_const,smul_eq_mul] at hl
  apply (Nat.le_div_iff_mul_le hm).mpr
  have h1 := Nat.mul_le_mul_right m hgain
  have h2' := Nat.mul_le_mul_right (roundClients N H label c).card hsmall
  nlinarith

end NearCube
