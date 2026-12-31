-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeExpand

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S U R T A : Finset (Word m)} {v w : Word m} {i j : Fin m} {c : Bool}

def edgeCharge (U : Finset (Word m)) (v : Word m) : ℕ :=
  2 * (m-1) + (m-2) * (nearBits v Uᶜ).card

@[simp] theorem mem_nearBits : i ∈ nearBits v R ↔ flipAt v i ∈ R := by
  simp [nearBits]

theorem bits_total (v : Word m) (U : Finset (Word m)) :
    (nearBits v U).card + (nearBits v Uᶜ).card = m := by
  simpa [nearBits] using Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun i => flipAt v i ∈ U)

theorem bits_count (U : Finset (Word m)) :
    (∑ v ∈ neighborsOf U, (nearBits v U).card) = m * U.card := by
  have he (i : Fin m) :
      ((neighborsOf U).filter fun v => flipAt v i ∈ U) = U.image (fun v => flipAt v i) := by
    ext v
    constructor
    · intro hv
      exact Finset.mem_image.mpr ⟨flipAt v i,(Finset.mem_filter.mp hv).2,flip_twice _ _⟩
    intro hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨neighbors_mem hu i,by rw [flip_twice]; exact hu⟩
  calc
    _ = ∑ v ∈ neighborsOf U, ∑ i : Fin m, (if flipAt v i ∈ U then 1 else 0) := by
      simp [nearBits,← Finset.sum_filter]
    _ = ∑ _i : Fin m, U.card := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter,he,Finset.sum_const,Finset.card_image_of_injective _ (bit_flip_inj i)]
      simp
    _ = _ := by simp

theorem edge_balance (U : Finset (Word m)) :
    (∑ v ∈ neighborsOf U, (nearBits v Uᶜ).card) + m * U.card =
      m * (neighborsOf U).card := by
  rw [← bits_count U,add_comm,← Finset.sum_add_distrib]
  simp [bits_total,mul_comm]

theorem charge_global (hm : 3 ≤ m) (hu : 4 * U.card ≤ 2^m) :
    (∑ v ∈ neighborsOf U, edgeCharge U v) + 2*(m-1)*m*U.card ≤
      2*(m-1)*m*(neighborsOf U).card := by
  have he := cube_expansion hm hu
  have hh := congrArg (fun a => (m-2) * a) (edge_balance U)
  have hid : 2*(m-1)*m = m^2 + (m-2)*m := by
    rw [show 2*(m-1) = m + (m-2) by omega,add_mul,sq]
  unfold edgeCharge
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.mul_sum,
    mul_comm (neighborsOf U).card,hid,add_mul,add_mul]
  change (m-2) * (_ + _) = _ at hh
  rw [mul_add,← mul_assoc,← mul_assoc] at hh
  omega

theorem partial_bits (hi : i ∈ nearBits v (neighborsOf U)) (hv : v ∉ U) :
    2 ≤ (nearBits v (neighborsOf U)).card ∧
      m - (nearBits v (neighborsOf U)).card + 1 ≤ (nearBits (flipAt v i) Uᶜ).card := by
  obtain ⟨j,hj⟩ := in_neighbors.mp (mem_nearBits.mp hi)
  have hij : i ≠ j := by
    rintro rfl
    rw [flip_twice] at hj
    contradiction
  have hmem (k : Fin m) (hk : flipAt (flipAt v i) k ∈ U) : k ∈ nearBits v (neighborsOf U) := by
    by_cases hki : k = i
    · rw [hki]; exact hi
    exact mem_nearBits.mpr (in_neighbors.mpr ⟨i,by rw [flips_commute v hki]; exact hk⟩)
  have hsub : insert i (nearBits (flipAt v i) U) ⊆ nearBits v (neighborsOf U) :=
    Finset.insert_subset hi (fun _ hk => hmem _ (mem_nearBits.mp hk))
  have hh := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [flip_twice,hv])] at hh
  have hcard := bits_total (flipAt v i) U
  have hc := bits_total v (neighborsOf U)
  exact ⟨Finset.one_lt_card.mpr ⟨i,hi,j,hmem j hj,hij⟩,by omega⟩

end NearCube
