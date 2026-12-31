-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeCharge
public import NearCube.FlatIndependent
public import NearCube.ParityHalf

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S U R T A : Finset (Word m)} {v w : Word m} {i j : Fin m} {c : Bool}

def fullPenalty (T A : Finset (Word m)) : Finset (Word m) :=
  T.filter fun v => ¬ hasNeighbor A v

theorem penalty_count (hm : 3 ≤ m) (ha : separated 2 A) (ht : oneNeighbor T) :
    A.card + parityMin T ≤ 2^(m-1) + (fullPenalty T A).card := by
  have hm' : 1 ≤ m := by omega
  have hex : ∃ c : Bool, (byParity A c).card ≤ (byParity A (!c)).card := by
    rcases le_total (byParity A false).card (byParity A true).card with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  obtain ⟨c,hc⟩ := hex
  let U := byParity A c
  let B := byParity A (!c)
  let R := neighborsOf U
  let D := colorClass m (!c)
  let X := byParity T c
  let Y := X ∩ neighborsOf R
  let Z := X \ neighborsOf R
  have hU : U ⊆ A := Finset.inter_subset_left
  have hB : B ⊆ A := Finset.inter_subset_left
  have hT : X ⊆ T := Finset.inter_subset_left
  have hZ : Z ⊆ X := Finset.sdiff_subset
  have hpp : U.card + B.card = A.card := parity_partition A c
  have hmin : parityMin T ≤ X.card := by
    unfold parityMin X
    cases c
    · exact min_le_left _ _
    exact min_le_right _ _
  have hpow : 2^m = (2:ℕ)*2^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel hm']
  have hsmall : 4*U.card ≤ 2^m := by
    have h := separated_card_bound hm' A ha
    change U.card ≤ B.card at hc
    omega
  have hY : Y.card + U.card ≤ R.card :=
    charge_count hm hsmall (fun v i j hi hj =>
      ht v i j (hT (Finset.mem_inter.mp hi).1) (hT (Finset.mem_inter.mp hj).1))
      Finset.inter_subset_right
  have hD : D.card = 2^(m-1) := color_card hm' _
  have hR : R ⊆ D := color_neighbors Finset.inter_subset_right
  have hBA : B ⊆ D \ R := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv).2,fun hn => ?_⟩
    obtain ⟨i,hi⟩ := in_neighbors.mp hn
    exact independent_flip ha (hB hv) i (hU hi)
  have hZ' (v) (hv : v ∈ Z) (i : Fin m) : flipAt v i ∈ D \ R := by
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hv
    refine Finset.mem_sdiff.mpr ⟨?_,fun hh => h2 (in_neighbors.mpr ⟨i,hh⟩)⟩
    simp [D,(in_parity.mp h1).2]
  have hZ1 : (Z.filter (hasNeighbor A)).card ≤ ((D \ R) \ B).card := by
    have hZ2 := missing_charges (T := Z)
      (fun v i j hi hj => ht v i j (hT (hZ hi)) (hT (hZ hj))) hZ' A
    exact hZ2.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hB))
  have hZ2 : Z ⊆ Z.filter (hasNeighbor A) ∪ fullPenalty T A := by
    intro v hv
    by_cases h : hasNeighbor A v
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,h⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT (hZ hv),h⟩)
  have hZ3 := (Finset.card_le_card hZ2).trans (Finset.card_union_le _ _)
  have hZ4 : Y.card + Z.card = X.card := Finset.card_inter_add_card_sdiff X (neighborsOf R)
  have hB' := Finset.card_le_card hBA
  have hR' := Finset.card_le_card hR
  rw [Finset.card_sdiff_of_subset hBA,Finset.card_sdiff_of_subset hR] at hZ1
  rw [Finset.card_sdiff_of_subset hR] at hB'
  omega

end NearCube
