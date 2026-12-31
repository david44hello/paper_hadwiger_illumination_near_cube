-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x z : Euc n} {i j : Fin n}

private lemma plain_cell_exclusion (hp : smallPerturb r ε) (hin : box z r ⊆ K)
    (hout : K ⊆ Q n) (hx : x ∈ frontier K) (hxK : x ∈ K)
    (hc : ∀ l, r ≤ depth w z l ∧ depth w z l ≤ 2-r)
    (hi : depth w x i ≤ r+(1-r)*depth w z i) (h : missesPlain K w z r i ε x)
    (N : Finset (Fin n)) (hiN : i ∉ N) (hcard : 2 ≤ N.card)
    (hon : ∀ l ∈ N, 2*(1-r)+ε^2 < depth w x l)
    (hoff : ∀ l, l ≠ i → l ∉ N → depth w x l ≤ r+2*ε^2) : False := by
  rcases hp with ⟨hr, _, he, _, he'⟩
  have he2 : 0 < ε^2 := pow_pos he 2
  have he1 : ε < 1 := by linarith only [he']
  have he2' : ε^2 < 1/100 := by
    rw [pow_two]
    apply lt_trans _ he'
    simpa only [mul_one] using mul_lt_mul_of_pos_left he1 he
  have hmul : (1-r)*depth w z i ≤ (1/3 : ℝ)*(4/3) := by
    apply mul_le_mul
    · linarith only [hr]
    · linarith only [hr, (hc i).2]
    · linarith only [hr, (hc i).1]
    · norm_num
  apply h N hiN hcard
  refine step_box hin hx (t := 1) (by norm_num) ?_
  intro l
  have hd := depth_in_cube hout hxK w l
  by_cases hl : l ∈ N
  · simp only [plain, if_pos hl, one_mul]
    apply abs_lt.mpr
    constructor
    · linarith only [hd.2, he2]
    · linarith only [hon l hl]
  · simp only [plain, if_neg hl, one_mul]
    apply abs_lt.mpr
    constructor
    · by_cases hli : l = i
      · subst l
        linarith only [hi, hmul, hr, he2']
      · linarith only [hoff l hli hl, hr, he2']
    · linarith only [hd.1, he2]

theorem ordinary_cell (hp : smallPerturb r ε) (hin : box z r ⊆ K)
    (hout : K ⊆ Q n) (hx : x ∈ frontier K) (hxK : x ∈ K)
    (hc : ∀ l, r ≤ depth w z l ∧ depth w z l ≤ 2-r)
    (hi : depth w x i ≤ r+(1-r)*depth w z i) (h : missesPlain K w z r i ε x) :
    (∀ l, l ≠ i → depth w x l ≤ r+2*ε^2) ∨
    ∃ j, j ≠ i ∧ r+2*ε^2 < depth w x j ∧
      ∀ l, l ≠ i → l ≠ j → depth w x l ≤ 2*(1-r)+ε^2 := by
  have hthreshold : 2*(1-r)+ε^2 ≤ r+2*ε^2 := by
    linarith only [hp.1, sq_nonneg ε]
  by_cases hbig : ∃ j, j ≠ i ∧ r+2*ε^2 < depth w x j
  · right
    obtain ⟨j, hji, hj⟩ := hbig
    refine ⟨j, hji, hj, ?_⟩
    intro l hli hlj
    apply le_of_not_gt
    intro hl
    let N : Finset (Fin n) :=
      Finset.univ.filter fun k => k ≠ i ∧ 2*(1-r)+ε^2 < depth w x k
    have hmem (k : Fin n) :
        k ∈ N ↔ k ≠ i ∧ 2*(1-r)+ε^2 < depth w x k := by
      simp [N]
    have hiN : i ∉ N := by
      intro hi'
      exact ((hmem i).mp hi').1 rfl
    have hjN : j ∈ N :=
      (hmem j).mpr ⟨hji, lt_of_le_of_lt hthreshold hj⟩
    have hlN : l ∈ N :=
      (hmem l).mpr ⟨hli, hl⟩
    have hcard : 2 ≤ N.card := by
      exact Finset.one_lt_card.mpr ⟨l, hlN, j, hjN, hlj⟩
    refine plain_cell_exclusion hp hin hout hx hxK hc hi h N hiN hcard ?_ ?_
    · intro k hk
      exact ((hmem k).mp hk).2
    · intro k hki hk
      have hle : depth w x k ≤ 2*(1-r)+ε^2 := by
        apply le_of_not_gt
        intro hgt
        exact hk ((hmem k).mpr ⟨hki, hgt⟩)
      exact hle.trans hthreshold
  · left
    intro l hli
    apply le_of_not_gt
    intro hl
    exact hbig ⟨l, hli, hl⟩

end NearCube
