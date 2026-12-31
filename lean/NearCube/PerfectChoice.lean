-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PerfectNeighbors

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ} {S T P U : Finset (Word m)} {v u w : Word m}
  {i j : Fin m} {c : Bool} {F : Set (Euc m)} {r : Word m → Coords m}
  {x z : Euc m} {a b : Coords m} {δ : ℝ}

theorem perfect_one (hp : perfectPacking P) : oneNeighbor P := by
  intro v i j hi hj
  apply flip_bit_inj v
  exact code_disjoint hp.1 hi hj (u := v)
    (in_code_ball.mpr (by rw [hammingDist_comm,hamming_flip]))
    (in_code_ball.mpr (by rw [hammingDist_comm,hamming_flip]))

theorem perfect_neighbor (hp : perfectPacking P) (hv : v ∉ P) :
    ∃ i, flipAt v i ∈ P := by
  obtain ⟨u,hu,hd⟩ := hp.2 v
  have hh := in_code_ball.mpr hd
  rw [code_ball_form,Finset.mem_insert] at hh
  rcases hh with rfl | hh
  · contradiction
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
  exact ⟨i,hu⟩

theorem perfect_parity_bound (hm : 3 ≤ m) (ho : Odd m) (ht : oneNeighbor T) (c : Bool) :
    (m+1)*(byParity T c).card ≤ 2^(m-1) :=
  odd_parity_bound hm ho (fun v i j hi hj =>
    ht v i j (in_parity.mp hi).1 (in_parity.mp hj).1)
    (c := c) (fun _ h => in_color.mpr (in_parity.mp h).2)

theorem perfect_parity (hm : 3 ≤ m) (ho : Odd m) (hp : perfectPacking P) (c : Bool) :
    (m+1)*(byParity P c).card = 2^(m-1) := by
  have h1 := perfect_parity_bound hm ho (perfect_one hp) c
  have h2 := perfect_parity_bound hm ho (perfect_one hp) (!c)
  have he := perfect_card hp
  rw [mul_comm,← parity_partition P c,mul_add] at he
  have hpow : (2:ℕ)^m = 2 * 2^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  omega

theorem few_perfect (hk : m+1 = 2^k) (T : Finset (Word m)) :
    ∃ P : Finset (Word m), perfectPacking P ∧ (m+1)*(P ∩ T).card ≤ T.card := by
  obtain ⟨f,hi,hz,hs⟩ := bit_labeling hk
  let C (t : BitVector k) := Finset.univ.filter fun v => bitSum f v = t
  have he (t) : C t ∩ T = T.filter (fun v => bitSum f v = t) := by
    ext v; simp [C,and_comm]
  obtain ⟨t,_,ht⟩ := Finset.exists_min_image Finset.univ
    (fun t => (C t ∩ T).card) Finset.univ_nonempty
  refine ⟨C t,⟨bit_separated hi hz _,bit_cover hs _⟩,?_⟩
  calc
    _ = ∑ _j : BitVector k, (C t ∩ T).card := by
      rw [Finset.sum_const,Finset.card_univ,bit_card,hk,smul_eq_mul]
    _ ≤ ∑ j : BitVector k, (C j ∩ T).card := Finset.sum_le_sum ht
    _ = ∑ j : BitVector k, ∑ v ∈ T, if bitSum f v = j then 1 else 0 := by
      simp [← Finset.sum_filter,he]
    _ = T.card := by rw [Finset.sum_comm]; simp

end NearCube
