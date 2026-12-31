-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeOverlap

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {α β : Type} [DecidableEq α] [DecidableEq β] {N : α → Finset β} {H : Finset α}

def roundClients {k : ℕ} [NeZero k] (N : α → Finset β) (H : Finset α) (label : α → Fin k)
    (c : Fin k) : Finset α :=
  H.filter fun v => ∃ u ∈ conflicts N H v, label v + label u = c

variable {k : ℕ} [NeZero k] {label : α → Fin k} {c : Fin k} {v u : α}

theorem round_mem : v ∈ roundClients N H label c ↔
    v ∈ H ∧ ∃ u ∈ conflicts N H v, label v + label u = c := Finset.mem_filter

theorem round_total (hinj : Set.InjOn label (H : Set α)) (N : α → Finset β) :
    (∑ c, (roundClients N H label c).card) = conflictSum N H := by
  have he (v) : Finset.univ.filter (fun c => ∃ u ∈ conflicts N H v, label v + label u = c) =
      (conflicts N H v).image (fun u => label v + label u) := by
    ext c; simp
  calc
    _ = ∑ c, ∑ v ∈ H, (if ∃ u ∈ conflicts N H v, label v + label u = c then 1 else 0) := by
      simp [roundClients,← Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm,conflictSum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_filter,he,Finset.sum_const,Finset.card_image_of_injOn]
      · simp
      exact fun i hi j hj heq => hinj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
        (add_left_cancel heq)

theorem round_best [NeZero H.card] (N : α → Finset β) :
    ∃ (label : α → Fin H.card) (c : Fin H.card),
      Set.InjOn label (H : Set α) ∧
        conflictSum N H ≤ H.card * (roundClients N H label c).card := by
  let e : ↥H ≃ Fin H.card := Fintype.equivFinOfCardEq (by simp)
  let label := fun v => if hv : v ∈ H then e ⟨v,hv⟩ else 0
  have hinj : Set.InjOn label (H : Set α) := by
    intro u hu v hv heq
    simp only [label,dif_pos (show u ∈ H from hu),dif_pos (show v ∈ H from hv)] at heq
    exact congrArg Subtype.val (e.injective heq)
  obtain ⟨c,_,hc⟩ := Finset.exists_max_image Finset.univ
    (fun c => (roundClients N H label c).card) Finset.univ_nonempty
  refine ⟨label,c,hinj,?_⟩
  rw [← round_total hinj N]
  apply le_trans (Finset.sum_le_sum hc)
  simp

end NearCube
