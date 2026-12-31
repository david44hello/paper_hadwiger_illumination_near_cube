-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ThreeData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {d : ℕ} {K : Set (Prism d)} {B : Set (Euc d)}
  {w : Word 3} {i j : Triple} {s t : ℝ} {a : Coords 3}
  {z : Prism d} {u : Euc d} {x : Euc 3} {f : Prism d →ₗ[ℝ] ℝ}

private lemma sum_off_pair (hb : edgeBound a i s) (j : Triple) :
    (∑ l, a l) ≤ 2*s*a i - |a j| := by
  have he : 2 * (∑ l, max (a l) 0) = (∑ l, a l) + ∑ l, |a l| := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases le_total (a l) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  have hh := Finset.sum_le_sum (s := Finset.univ.erase j) (fun k _ => hb k)
  rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  norm_num at hh
  have hsplit := Finset.add_sum_erase Finset.univ (fun l => |a l|) (Finset.mem_univ j)
  linarith

theorem three_algebra (hs : s ∈ Icc (0:ℝ) (1/2)) (hb : edgeBound a i s) :
    (∑ j, a j) ≤ 0 ∧ ((∑ j, a j) = 0 → a = 0 ∨ specialForm a i s) := by
  rcases le_or_gt (a i) 0 with hi | hi
  · have hl := mul_nonpos_of_nonneg_of_nonpos hs.1 hi
    refine ⟨by linarith [sum_off_pair hb i,abs_nonneg (a i)],fun he => Or.inl ?_⟩
    funext j
    exact abs_eq_zero.mp (by linarith [sum_off_pair hb j,abs_nonneg (a j)])
  have hu := mul_le_mul_of_nonneg_right hs.2 hi.le
  have hv := sum_off_pair hb i
  rw [abs_of_pos hi] at hv
  refine ⟨by linarith,fun he => Or.inr ?_⟩
  have hs' : s = 1/2 := (mul_left_inj' hi.ne').mp (by linarith)
  refine ⟨hs',a i / 2,by positivity,fun j => ?_⟩
  by_cases hj : j = i
  · rw [if_pos hj,hj]; ring
  rw [if_neg hj]
  have aux (k : Triple) (hk : k ≠ i) : a k ≤ -(a i / 2) := by
    have h1 := hb k
    rw [← Finset.add_sum_erase _ (fun l => max (a l) 0) (Finset.mem_univ i),
      max_eq_left hi.le] at h1
    have h2 := Finset.single_le_sum (f := fun l => max (a l) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩)
    rcases le_total (a k) 0 with h | h
    · rw [abs_of_nonpos h] at h1
      linarith [le_max_right (a k) 0]
    · rw [abs_of_nonneg h] at h1
      linarith [le_max_left (a k) 0]
  refine (aux j hj).antisymm ?_
  by_contra! hj'
  have ht := Finset.sum_lt_sum (s := Finset.univ.erase i)
    (fun k hk => aux k (Finset.mem_erase.mp hk).1)
    ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩,hj'⟩
  rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  norm_num at ht
  linarith [Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)]

theorem three_shrink (hs : s ∈ Icc (0:ℝ) (1/2)) (hb : edgeBound a i s)
    (hh : j ≠ i → a i ≤ s*a i) (hne : a ≠ 0) : (∑ l, a l) - a j/2 < 0 := by
  obtain ⟨hu,he⟩ := three_algebra hs hb
  rcases le_or_gt (a i) 0 with hi | hi
  · have ht : (∑ l, a l) < 0 := by
      refine lt_of_le_of_ne hu fun h => ?_
      rcases he h with h0 | ⟨_,L,hL,hf⟩
      · exact hne h0
      · have h1 := hf i
        rw [if_pos rfl] at h1
        linarith
    linarith [sum_off_pair hb j,mul_nonpos_of_nonneg_of_nonpos hs.1 hi,neg_le_abs (a j)]
  have hj : j = i := by
    by_contra hj
    linarith [hh hj,mul_le_mul_of_nonneg_right hs.2 hi.le]
  rw [hj]; linarith

end NearCube
