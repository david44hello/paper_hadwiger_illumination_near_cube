-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TransitionExchange
public import NearCube.TransitionPair

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

theorem dense_layer (hm : 1 ≤ m) (hn : 100*m^2 ≤ n)
    (he : n ≤ A.card + 10*m) (c : Word n) (hd : ∀ x ∈ A, hammingDist x c = 2) :
    ∃ X ⊆ A, m ≤ X.card ∧ X.card ≤ 2*m ∧
      (X.biUnion fun x => flipSet x ∩ flipSet c).card ≤ X.card+1 := by
  let f := fun x => flipSet x ∩ flipSet c
  have hs : A.biUnion f ⊆ flipSet c := by
    intro v hv
    obtain ⟨x,_,h⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_inter.mp h).2
  have hu := Finset.card_le_card hs
  rw [flip_center_card] at hu
  refine find_exchange hm (fun x hx => flip_two x c ?_) ?_
  · intro he
    have h := hd x hx
    rw [he,hammingDist_self] at h
    omega
  have ha : (m-1) * (A.biUnion f).card + m*(m-1) < m * A.card := by
    have h1 := Nat.mul_le_mul_left (m-1) hu
    have h2 := Nat.mul_le_mul_left m he
    have h3 : (m-1)+1 = m := by omega
    have h4 : (m-1)*n + n = m*n := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,h3]
    have h5 : m*(m-1) ≤ m*m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    nlinarith
  exact ha

end NearCube
