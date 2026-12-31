-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FlatData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S A T : Finset (Word m)} {r : Word m → Coords m}
  {v w u : Word m} {i j : Fin m} {x z d : Euc m} {t : ℝ} {a : Coords m}

theorem cut_proper (hr : cutRadii S r) (v : Word m) (i : Fin m) :
    ∃ a : Coords m, (∀ k, 0 < a k) ∧ ∀ k, k ≠ i → flipAt v k ∈ S → cutRow r v a k := by
  let a := fun k => if k = i then 1 else if flipAt v k ∈ S then r (flipAt v k) k/2 else 1
  have ha (k) : 0 < a k := by
    unfold a
    split_ifs with _ h
    · exact zero_lt_one
    · exact half_pos (hr.1 _ h _).1
    exact zero_lt_one
  refine ⟨a,ha,?_⟩
  intro k hk hw
  have hc := hr.1 _ hw
  have hh : 1 ≤ a i / r (flipAt v k) i := by
    rw [le_div_iff₀ (hc i).1,one_mul,show a i = 1 by simp [a]]
    exact (hc i).2
  have ht : a k / r (flipAt v k) k < 1 := by
    rw [div_lt_iff₀ (hc k).1,one_mul,show a k = r (flipAt v k) k/2 by simp [a,hk,hw]]
    exact half_lt_self (hc k).1
  exact (ht.trans_le hh).trans_le (Finset.single_le_sum
    (f := fun j => a j / r (flipAt v k) j)
    (fun j _ => div_nonneg (ha j).le (hc j).1.le)
    (Finset.mem_erase.mpr ⟨hk.symm,Finset.mem_univ i⟩))

theorem cut_short (hm : 3 ≤ m) (hr : cutRadii S r) (hv : v ∈ cutBad S r) :
    ∃ i, r (flipAt v i) i < 1 := by
  by_contra! hh
  obtain ⟨_,hs,hn⟩ := Finset.mem_filter.mp hv
  apply hn
  refine ⟨fun _ => 1,fun _ => zero_lt_one,fun i => ?_⟩
  have hc := hr.1 _ (hs i)
  have h : (1:ℝ) < ∑ _j ∈ Finset.univ.erase i, (1:ℝ) := by
    rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact_mod_cast (show 1 < m - 1 by omega)
  have hle (j) : (1:ℝ) ≤ 1 / r (flipAt v i) j := by
    rw [le_div_iff₀ (hc j).1,one_mul]; exact (hc j).2
  unfold cutRow
  rw [le_antisymm (hc i).2 (hh i),div_one]
  exact h.trans_le (Finset.sum_le_sum fun j _ => hle j)

end NearCube
