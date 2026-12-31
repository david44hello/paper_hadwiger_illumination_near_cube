-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeEdges
public import NearCube.FlatData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S U R T A : Finset (Word m)} {v w : Word m} {i j : Fin m} {c : Bool}

theorem charge_arith {k : ℕ} (h2 : 2 ≤ k) (hkm : k ≤ m) :
    2*(m-1)*m ≤ k*(2*(m-1) + (m-2)*(m-k+1)) := by
  have hh : 2*(m-1)*m + (k-2)*((m-k)*(m-2)+m) = k*(2*(m-1) + (m-2)*(m-k+1)) := by
    obtain ⟨a,h⟩ := Nat.exists_eq_add_of_le h2
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hkm
    subst m k
    rw [show 2+a+b-1 = 1+a+b by omega,show 2+a-2 = a by omega,
      show 2+a+b-(2+a) = b by omega,show 2+a+b-2 = a+b by omega]
    ring
  omega

theorem charge_local (hv : v ∈ neighborsOf (neighborsOf U)) :
    2*(m-1)*m ≤ ∑ i ∈ nearBits v (neighborsOf U), edgeCharge U (flipAt v i) := by
  by_cases he : nearBits v (neighborsOf U) = Finset.univ
  · rw [he]
    calc
      _ = ∑ _i : Fin m, 2*(m-1) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _
  have hn : v ∉ U := by
    intro hh
    exact he (Finset.eq_univ_of_forall fun i => mem_nearBits.mpr (neighbors_mem hh i))
  obtain ⟨i,hi⟩ := in_neighbors.mp hv
  have hk := (partial_bits (mem_nearBits.mpr hi) hn).1
  let k := (nearBits v (neighborsOf U)).card
  have hkm : k ≤ m := by simpa [k] using Finset.card_le_univ (nearBits v (neighborsOf U))
  apply (charge_arith hk hkm).trans
  rw [← smul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun j hj => Nat.add_le_add (le_refl _) ?_
  exact Nat.mul_le_mul_left _ (partial_bits hj hn).2

theorem charge_count (hm : 3 ≤ m) (hu : 4 * U.card ≤ 2^m)
    (ht : oneNeighbor T) (hs : T ⊆ neighborsOf (neighborsOf U)) :
    T.card + U.card ≤ (neighborsOf U).card := by
  let L := fun v : Word m => (nearBits v (neighborsOf U)).image (flipAt v)
  have hsub : T.biUnion L ⊆ neighborsOf U := by
    intro z hz
    obtain ⟨v,_,hh⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hh
    exact mem_nearBits.mp hi
  have hd : Set.PairwiseDisjoint (T : Set (Word m)) L := by
    intro v hv w hw hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hz
    obtain ⟨j,hj,he'⟩ := Finset.mem_image.mp hz'
    have hv' : flipAt z i = v := by rw [← he,flip_twice]
    have hw' : flipAt z j = w := by rw [← he',flip_twice]
    have hij := ht z i j (hv'.symm ▸ hv) (hw'.symm ▸ hw)
    exact hne (by rw [← hv',← hw',hij])
  have hle : 2*(m-1)*m*T.card ≤ ∑ z ∈ neighborsOf U, edgeCharge U z := by
    apply le_trans _ (Finset.sum_le_sum_of_subset hsub)
    rw [Finset.sum_biUnion hd,mul_comm,← smul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun v hv => ?_
    unfold L
    rw [Finset.sum_image (flip_bit_inj v).injOn]
    exact charge_local (hs hv)
  have he := charge_global hm hu
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*(m-1)*m by
    have : 0 < m - 1 := by omega
    positivity)
  rw [mul_add]
  exact (Nat.add_le_add hle (le_refl _)).trans he

end NearCube
