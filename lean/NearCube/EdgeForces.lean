-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EqualData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ} {H : Finset (Fin m)} {y : Euc m} {b v : Word m}
  {u : Coords m} {a : Word m → Coords m}

private def edgeCost (r t : ℝ) : ℝ := max r 0 - r * t

private lemma edge_cost_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (r : ℝ) :
    0 ≤ edgeCost r t ∧ edgeCost r t ≤ |r| := by
  unfold edgeCost
  rcases le_total 0 r with hr | hr
  · rw [max_eq_left hr, abs_of_nonneg hr]
    constructor <;>
      nlinarith [mul_nonneg hr ht.1, mul_le_mul_of_nonneg_left ht.2 hr]
  · rw [max_eq_right hr, abs_of_nonpos hr]
    have h₁ := mul_nonneg (neg_nonneg.mpr hr) ht.1
    have h₂ := mul_nonneg (neg_nonneg.mpr hr) (sub_nonneg.mpr ht.2)
    constructor <;> nlinarith

private lemma edge_twice_max (r : ℝ) :
    2 * max r 0 = |r| + r := by
  rcases le_total 0 r with hr | hr
  · rw [max_eq_left hr, abs_of_nonneg hr]
    ring
  · rw [max_eq_right hr, abs_of_nonpos hr]
    ring

private lemma edge_cost_pair {r s t : ℝ}
    (h : (r + s) * t = max (r + s) 0) :
    2 * (edgeCost r t + edgeCost s t) = |r| + |s| - |r + s| := by
  rw [add_mul] at h
  unfold edgeCost
  linarith only [h, edge_twice_max r, edge_twice_max s, edge_twice_max (r + s)]

private lemma edge_signed {r d : ℝ} (hd : d = 1 ∨ d = -1)
    (hr : 1 ≤ r * d) : |r| = r * d := by
  have ha : |d| = 1 := by
    rcases hd with h | h <;> simp [h]
  have he := abs_of_nonneg (show 0 ≤ r * d by linarith)
  rw [abs_mul, ha, mul_one] at he
  exact he

private lemma edge_inner_zero {r s d : ℝ} (hd : d = 1 ∨ d = -1)
    (hr : 1 ≤ r * d) (hs : 1 ≤ s * d) :
    |r| + |s| - |r + s| = 0 := by
  have h : 1 ≤ (r + s) * d := by
    rw [add_mul]
    linarith
  rw [edge_signed hd hr, edge_signed hd hs, edge_signed hd h, add_mul]
  ring

private lemma edge_outer_zero {r s : ℝ} (hr : |r| = 1) (hs : |s| = 1)
    (hne : r + s ≠ 0) :
    |r| + |s| - |r + s| = 0 := by
  have he : r^2 = s^2 := by rw [← sq_abs r,← sq_abs s,hr,hs]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · subst s
    rw [← two_mul r,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    ring
  exact (hne (by linarith)).elim

private lemma edge_flip_diag (v : Word m) (i j : Fin m) :
    diagonal (flipAt v i) j =
      if j = i then -diagonal v j else diagonal v j := by
  change -(if flipAt v i j then (1 : ℝ) else -1) =
    if j = i then -(-(if v j then (1 : ℝ) else -1))
    else -(if v j then (1 : ℝ) else -1)
  by_cases h : j = i
  · subst j
    cases hv : v i <;> simp [flipAt, hv]
  · simp [flipAt, h]

private lemma edge_pad {D O : Finset (Fin m)} (hDO : D ⊆ O)
    (hD : D.card ≤ k) (hO : k ≤ O.card) :
    ∃ S : Finset (Fin m), D ⊆ S ∧ S ⊆ O ∧ S.card = k := by
  have aux (n : ℕ) (hn : D.card + n ≤ O.card) :
      ∃ S : Finset (Fin m), D ⊆ S ∧ S ⊆ O ∧ S.card = D.card + n := by
    induction n with
    | zero =>
      exact ⟨D, fun _ hj => hj, hDO, by simp⟩
    | succ n ih =>
      obtain ⟨S, hDS, hSO, hS⟩ := ih (by omega)
      have hex : ∃ j ∈ O, j ∉ S := by
        by_contra h
        have hOS : O ⊆ S := by
          intro j hj
          by_contra hjS
          exact h ⟨j, hj, hjS⟩
        have hc := Finset.card_le_card hOS
        omega
      obtain ⟨j, hj, hjS⟩ := hex
      refine ⟨insert j S, ?_, ?_, ?_⟩
      · intro l hl
        exact Finset.mem_insert.mpr (Or.inr (hDS hl))
      · intro l hl
        rcases Finset.mem_insert.mp hl with he | he
        · exact he.symm ▸ hj
        · exact hSO he
      · rw [Finset.card_insert_of_notMem hjS]
        omega
  obtain ⟨S, hDS, hSO, hS⟩ := aux (k - D.card) (by omega)
  exact ⟨S, hDS, hSO, by omega⟩

private def edgeContact (k : ℕ) (p q : Coords m) : Prop :=
  ∀ S : Finset (Fin m), S.card = k →
    ∃ x ∈ unitCube m, (k : ℝ) ≤ loss p x ∧ (k : ℝ) ≤ loss q x ∧
      ∀ j, (j ∉ S ∨ p j + q j = 0) →
        2 * (edgeCost (p j) (x j) + edgeCost (q j) (x j)) =
          |p j| + |q j| - |p j + q j|

private lemma edge_joint {w : Word m} (hj : joint k y a)
    (hl : loss (a v) y = k) (hl' : loss (a w) y = k) :
    edgeContact k (a v) (a w) := by
  intro S hS
  let c : Word m := fun j => decide (0 ≤ a v j + a w j)
  obtain ⟨x, hx, hfix, hf⟩ := hj S hS c
  refine ⟨x, hx, ?_, ?_, ?_⟩
  · rw [← hl, loss_eq, loss_eq]
    exact sub_le_sub_left (hf v) _
  · rw [← hl', loss_eq, loss_eq]
    exact sub_le_sub_left (hf w) _
  · intro j h
    apply edge_cost_pair
    rcases h with h | h
    · rw [hfix j h]
      change (a v j + a w j) *
        (if decide (0 ≤ a v j + a w j) then (1 : ℝ) else 0) =
          max (a v j + a w j) 0
      by_cases he : 0 ≤ a v j + a w j
      · simp [he, max_eq_left he]
      · simp [he, max_eq_right (lt_of_not_ge he).le]
    · simp [h]

private lemma edge_coord_bound {i : Fin m} {p q : Coords m}
    (hi : i ∈ H) (hp : shape H v p) (hq : shape H (flipAt v i) q)
    (j : Fin m) :
    |p j| + |q j| - |p j + q j| ≤
      p j * diagonal v j + q j * diagonal (flipAt v i) j + 2 -
        (if j ∈ H then (4 : ℝ) else 0) +
        (if j = i then (2 : ℝ) else 0) := by
  by_cases he : j = i
  · subst j
    rw [if_pos hi, if_pos rfl,
      edge_signed (diagonal_entry v i) (hp.1 i hi),
      edge_signed (diagonal_entry (flipAt v i) i) (hq.1 i hi)]
    linarith only [abs_nonneg (p i + q i)]
  have hd : diagonal (flipAt v i) j = diagonal v j := by
    rw [edge_flip_diag, if_neg he]
  by_cases hj : j ∈ H
  · have hr := hp.1 j hj
    have hs := hq.1 j hj
    rw [hd] at hs
    rw [edge_inner_zero (diagonal_entry v j) hr hs, hd,
      if_pos hj, if_neg he]
    linarith
  · have ha : |diagonal v j| = 1 := by
      rcases diagonal_entry v j with h | h <;> simp [h]
    have h := neg_abs_le ((p j + q j) * diagonal v j)
    rw [abs_mul, ha, mul_one, add_mul] at h
    rw [hp.2.1 j hj, hq.2.1 j hj, hd, if_neg hj, if_neg he]
    linarith only [h]

private lemma edge_total_bound {i : Fin m} {p q : Coords m}
    (hm : m = 3*k) (hH : H.card = k) (hi : i ∈ H)
    (hp : shape H v p) (hq : shape H (flipAt v i) q) :
    (∑ j, (|p j| + |q j| - |p j + q j|)) ≤ 2 * (k : ℝ) + 2 := by
  have hp0 := hp.2.2
  have hq0 := hq.2.2
  rw [form_apply] at hp0 hq0
  have hfour :
      (∑ j : Fin m, if j ∈ H then (4 : ℝ) else 0) = (k : ℝ) * 4 := by
    have hf : Finset.univ.filter (fun j => j ∈ H) = H := by
      ext j
      simp
    rw [← Finset.sum_filter, hf]
    simp [hH]
  calc
    _ ≤ ∑ j, (p j * diagonal v j + q j * diagonal (flipAt v i) j + 2 -
        (if j ∈ H then (4 : ℝ) else 0) +
        (if j = i then (2 : ℝ) else 0)) := by
      exact Finset.sum_le_sum fun j _ => edge_coord_bound hi hp hq j
    _ = 2 * (k : ℝ) + 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_add_distrib, hp0, hq0, hfour]
      simp [hm] <;> ring

private lemma edge_few_differences {i : Fin m} {p q : Coords m}
    (hk : 2 ≤ k) (hm : m = 3*k) (hH : H.card = k) (hi : i ∈ H)
    (hp : shape H v p) (hq : shape H (flipAt v i) q)
    (hc : edgeContact k p q) :
    ((Hᶜ).filter (fun j => p j + q j = 0)).card < k := by
  let D := (Hᶜ).filter (fun j => p j + q j = 0)
  change D.card < k
  by_contra h
  have hD : k ≤ D.card := Nat.le_of_not_gt h
  obtain ⟨T, _, hTD, hT⟩ :=
    edge_pad (k := k) (Finset.empty_subset D) (by simp) hD
  obtain ⟨x, _, hpx, hqx, hx⟩ := hc T hT
  have he : 2 * (loss p x + loss q x) =
      ∑ j, (|p j| + |q j| - |p j + q j|) := by
    change 2 * ((∑ j, edgeCost (p j) (x j)) +
      (∑ j, edgeCost (q j) (x j))) = _
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply hx j
    by_cases hj : j ∈ T
    · exact Or.inr (Finset.mem_filter.mp (hTD hj)).2
    · exact Or.inl hj
  have hu := edge_total_bound hm hH hi hp hq
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith only [he, hu, hpx, hqx, hk']

private lemma edge_cost_at_free {S : Finset (Fin m)} {i : Fin m}
    {p : Coords m} {x : Euc m} (hiS : i ∉ S)
    (hS : S.card + 1 = k) (hx : x ∈ unitCube m)
    (hl : (k : ℝ) ≤ loss p x)
    (hw : ∀ j ∈ S, |p j| = 1)
    (hz : ∀ j ∉ insert i S, edgeCost (p j) (x j) = 0) :
    1 ≤ edgeCost (p i) (x i) := by
  have hle : (∑ j ∈ S, edgeCost (p j) (x j)) ≤ (S.card : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ S, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        exact (edge_cost_bounds (hx j) (p j)).2.trans_eq (hw j hj)
      _ = _ := by simp
  have he : loss p x =
      edgeCost (p i) (x i) + ∑ j ∈ S, edgeCost (p j) (x j) := by
    calc
      loss p x = ∑ j ∈ insert i S, edgeCost (p j) (x j) := by
        change (∑ j, edgeCost (p j) (x j)) = _
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        exact hz j hj
      _ = _ := by rw [Finset.sum_insert hiS]
  have hcard : (S.card : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hS
  linarith only [hle, he, hl, hcard]

private lemma edge_two_costs {i : Fin m} {p q : Coords m}
    (hk : 2 ≤ k) (hm : m = 3*k) (hH : H.card = k) (hi : i ∈ H)
    (hp : shape H v p) (hq : shape H (flipAt v i) q)
    (hc : edgeContact k p q) :
    ∃ t : ℝ, 1 ≤ edgeCost (p i) t ∧ 1 ≤ edgeCost (q i) t := by
  let D := (Hᶜ).filter (fun j => p j + q j = 0)
  have hD : D.card < k := edge_few_differences hk hm hH hi hp hq hc
  have hDO : D ⊆ Hᶜ := Finset.filter_subset _ _
  have hO : (Hᶜ).card = 2*k := by
    rw [Finset.card_compl, Fintype.card_fin, hH]
    omega
  obtain ⟨S, hDS, hSO, hS⟩ :=
    edge_pad (k := k - 1) hDO (by omega) (by omega)
  have hout : ∀ j ∈ S, j ∉ H := by
    intro j hj
    exact Finset.mem_compl.mp (hSO hj)
  have hiS : i ∉ S := fun h => hout i h hi
  have hcard : S.card + 1 = k := by omega
  have hface : (insert i S).card = k := by
    rw [Finset.card_insert_of_notMem hiS, hcard]
  obtain ⟨x, hx, hpx, hqx, hpair⟩ := hc (insert i S) hface
  have hz : ∀ j ∉ insert i S,
      edgeCost (p j) (x j) = 0 ∧ edgeCost (q j) (x j) = 0 := by
    intro j hj
    have hji : j ≠ i := fun h => hj (Finset.mem_insert.mpr (Or.inl h))
    have hjS : j ∉ S := fun h => hj (Finset.mem_insert.mpr (Or.inr h))
    have hzero : |p j| + |q j| - |p j + q j| = 0 := by
      by_cases hjH : j ∈ H
      · have hqj := hq.1 j hjH
        rw [edge_flip_diag, if_neg hji] at hqj
        exact edge_inner_zero (diagonal_entry v j) (hp.1 j hjH) hqj
      · apply edge_outer_zero (hp.2.1 j hjH) (hq.2.1 j hjH)
        intro he
        exact hjS (hDS (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hjH, he⟩))
    have hsum := (hpair j (Or.inl hj)).trans hzero
    have hr := (edge_cost_bounds (hx j) (p j)).1
    have hs := (edge_cost_bounds (hx j) (q j)).1
    constructor <;> linarith only [hsum, hr, hs]
  refine ⟨x i, ?_, ?_⟩
  · exact edge_cost_at_free hiS hcard hx hpx
      (fun j hj => hp.2.1 j (hout j hj)) (fun j hj => (hz j hj).1)
  · exact edge_cost_at_free hiS hcard hx hqx
      (fun j hj => hq.2.1 j (hout j hj)) (fun j hj => (hz j hj).2)

private lemma edge_numbers {r s : ℝ} (hpos : 0 < r + s)
    (hmul : r + s ≤ r * s) :
    4 ≤ r + s ∧ (r + s = 4 → r = 2) := by
  have h : 4 * (r + s) ≤ (r + s) * (r + s) := by
    nlinarith only [hmul, sq_nonneg (r - s)]
  refine ⟨le_of_mul_le_mul_right h hpos, ?_⟩
  intro he
  have hs : s = 4 - r := by linarith
  rw [hs] at hmul
  have hz : (r - 2) * (r - 2) = 0 := by
    nlinarith only [hmul, sq_nonneg (r - 2)]
  rcases mul_eq_zero.mp hz with hzero | hzero <;> linarith

private lemma edge_scalar {r s d t : ℝ} (hd : d = 1 ∨ d = -1)
    (hr : 1 ≤ r * d) (hs : 1 ≤ s * (-d))
    (hrt : 1 ≤ edgeCost r t) (hst : 1 ≤ edgeCost s t) :
    4 ≤ |r| + |s| ∧ (|r| + |s| = 4 → |r| = 2) := by
  have hpos : 0 < |r| + |s| := by
    rw [edge_signed hd hr]
    linarith [abs_nonneg s]
  have hcancel :
      |s| * edgeCost r t + |r| * edgeCost s t = |r| * |s| := by
    unfold edgeCost
    rcases hd with hd | hd <;> rw [hd] at hr hs
    · have hr0 : 0 ≤ r := by linarith
      have hs0 : s ≤ 0 := by linarith
      rw [abs_of_nonneg hr0, abs_of_nonpos hs0,
        max_eq_left hr0, max_eq_right hs0]
      ring
    · have hr0 : r ≤ 0 := by linarith
      have hs0 : 0 ≤ s := by linarith
      rw [abs_of_nonpos hr0, abs_of_nonneg hs0,
        max_eq_right hr0, max_eq_left hs0]
      ring
  have hmul : |r| + |s| ≤ |r| * |s| := by
    have h₁ := mul_le_mul_of_nonneg_left hrt (abs_nonneg s)
    have h₂ := mul_le_mul_of_nonneg_left hst (abs_nonneg r)
    linarith only [hcancel, h₁, h₂]
  exact edge_numbers hpos hmul

theorem edge_forces (hk : 2 ≤ k) (hm : m = 3*k) (hH : H.card = k)
    (hj : joint k y a) {i : Fin m} (hi : i ∈ H) (v : Word m)
    (hv : shape H v (a v)) (hv' : shape H (flipAt v i) (a (flipAt v i)))
    (hl : loss (a v) y = k) (hl' : loss (a (flipAt v i)) y = k) :
    4 ≤ |a v i| + |a (flipAt v i) i| ∧
      (|a v i| + |a (flipAt v i) i| = 4 → |a v i| = 2) := by
  have hc := edge_joint hj hl hl'
  obtain ⟨t, ht, ht'⟩ := edge_two_costs hk hm hH hi hv hv' hc
  have hs := hv'.1 i hi
  rw [edge_flip_diag, if_pos rfl] at hs
  exact edge_scalar (diagonal_entry v i) (hv.1 i hi) hs ht ht'

end NearCube
