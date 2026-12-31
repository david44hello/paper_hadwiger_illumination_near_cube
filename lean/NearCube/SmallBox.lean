-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SmallSign
public import NearCube.GapFamily

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

variable {g : GapData α} {χ : Word n → Bool} {P : Word n → GridCenters m}
  {b : Word n} {U : Set (Euc m)}

theorem GapFamily.small_box (f : GapFamily g K T χ P)
    (hx : x ∈ Q m) (hs : ¬manyBits g.r x)
    (hi : |x i - (1-g.r)*d i| ≤ 1-T/4)
    (hd : ∀ j, j ≠ i → d j = meshSign (nearestWord x j)) :
    box (x - (1-g.r) • d) (T/10) ⊆ scaledCore m α (T/20) := by
  have ht := f.tpos
  have hu := f.tsmall.trans_lt g.max_small
  have hr := g.small
  have h1 (j) : |x j - (1-g.r)*d j| ≤ 1-T/4 := by
    by_cases he : j = i
    · exact he.symm ▸ hi
    rw [hd j he]
    exact (plain_bit g.pos hr hx j).1.trans (by linarith)
  have h2 (j) : |x j - (1-g.r)*d j| ≤ (g.r + (if j ∈ activeBits g.r x then 1 else 0)) +
      if j = i then 1 else 0 := by
    by_cases he : j = i
    · rw [ite_eq_left he]
      split <;> linarith [h1 j,g.pos]
    rw [hd j he,ite_eq_right he,add_zero]
    exact (plain_bit g.pos hr hx j).2
  apply core_box (show T/20 < 1 by linarith)
  · intro j
    change |x j - (1-g.r)*d j| + T/10 ≤ _
    linarith [h1 j]
  have h3 := Finset.sum_le_sum (s := Finset.univ) fun j _ => h2 j
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq',← Finset.sum_filter] at h3
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,
    mul_one,Finset.mem_univ,ite_true] at h3
  have hm : (100:ℝ) ≤ m := by exact_mod_cast f.ready.size
  have ha : 0.1 ≤ (1-T/20)*α := by nlinarith [g.alphaLower]
  have hl := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) m)
  unfold manyBits at hs
  change (∑ j, |x j - (1-g.r)*d j|) + _ ≤ _
  nlinarith

end NearCube
