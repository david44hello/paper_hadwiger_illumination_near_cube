-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x z : Euc n} {i j : Fin n}

private def edgeSide (w : Word n) (z : Euc n) (r : ℝ) (i : Fin n)
    (A ε : ℝ) (v : Euc n) (N : Finset (Fin n)) : Euc n :=
  if h : N.card = 1 then
    inward w (perturbed w z r i (Finset.card_eq_one.mp h).choose A ε)
  else if 2 ≤ N.card then
    inward w (plain w z r ε N)
  else v

private lemma paired_miss (h : illuminationNumber K = 2^n) (i : Fin n)
    (f g : Finset (Fin n) → Euc n) (h0 : f ∅ = g ∅) :
    ∃ x ∈ frontier K, ∀ N : Finset (Fin n), i ∉ N →
      ¬ Illuminates K (f N) x ∧ ¬ Illuminates K (g N) x := by
  classical
  let L : Finset (Fin n) → Euc n :=
    fun B => if i ∈ B then g (B.erase i) else f B
  let S := (Finset.univ : Finset (Fin n)).powerset
  have hmem (B : Finset (Fin n)) : B ∈ S :=
    Finset.mem_powerset.mpr (Finset.subset_univ B)
  have hdup : L ∅ = L {i} := by
    simp [L, h0]
  have hcard : (S.image L).card < S.card := by
    refine lt_of_le_of_ne Finset.card_image_le ?_
    intro heq
    have hinj : Set.InjOn L (S : Set (Finset (Fin n))) :=
      Finset.card_image_iff.mp heq
    have hbad : (∅ : Finset (Fin n)) = {i} :=
      hinj (hmem ∅) (hmem {i}) hdup
    have hc := congrArg Finset.card hbad
    simp at hc
  have hsize : S.card = 2^n := by
    simp only [S, Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
  rw [hsize] at hcard
  by_contra hnone
  apply not_le_of_gt hcard
  rw [← h]
  change minLights K (frontier K) ≤ (S.image L).card
  apply minLights_le_of_illuminatesSet
  intro x hx
  by_contra hfail
  have hm (B : Finset (Fin n)) : ¬ Illuminates K (L B) x := by
    intro hb
    exact hfail ⟨L B, Finset.mem_image.mpr ⟨B, hmem B, rfl⟩, hb⟩
  apply hnone
  refine ⟨x, hx, ?_⟩
  intro N hi
  constructor
  · simpa only [L, if_neg hi] using hm N
  · simpa only [L, if_pos (Finset.mem_insert_self i N), Finset.erase_insert hi]
      using hm (insert i N)

private lemma edgeSide_misses {v : Euc n}
    (hm : ∀ N : Finset (Fin n), i ∉ N →
      ¬ Illuminates K (edgeSide w z r i A ε v N) x) :
    ¬ Illuminates K v x ∧ missesAt K w z r i A ε x ∧
      missesPlain K w z r i ε x := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [edgeSide] using hm ∅ (by simp)
  · intro j hji
    have h1 : ({j} : Finset (Fin n)).card = 1 := by simp
    have hj : (Finset.card_eq_one.mp h1).choose = j := by
      simpa using (Finset.card_eq_one.mp h1).choose_spec.symm
    have hmiss := hm {j} (by simp [Ne.symm hji])
    rw [edgeSide, dif_pos h1, hj] at hmiss
    exact hmiss
  · intro N hi hN
    have h1 : N.card ≠ 1 := by omega
    have hmiss := hm N hi
    rw [edgeSide, dif_neg h1, if_pos hN] at hmiss
    exact hmiss

theorem edge_miss (h : illuminationNumber K = 2^n) (w : Word n) (z : Euc n)
    (r : ℝ) (i : Fin n) (A ε : ℝ) (v : Euc n) :
    ∃ x ∈ frontier K, ¬ Illuminates K v x ∧
      missesAt K w z r i A ε x ∧ missesAt K (flipAt w i) z r i (2*(1-r)-A) ε x ∧
      missesPlain K w z r i ε x ∧ missesPlain K (flipAt w i) z r i ε x := by
  obtain ⟨x, hx, hm⟩ := paired_miss h i
    (edgeSide w z r i A ε v)
    (edgeSide (flipAt w i) z r i (2*(1-r)-A) ε v)
    (by simp [edgeSide])
  obtain ⟨hv, ha, hp⟩ :=
    edgeSide_misses (i := i) (fun N hi => (hm N hi).1)
  obtain ⟨_, ha', hp'⟩ :=
    edgeSide_misses (i := i) (fun N hi => (hm N hi).2)
  exact ⟨x, hx, hv, ha, ha', hp, hp'⟩

end NearCube
