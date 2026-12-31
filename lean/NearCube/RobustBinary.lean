-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.RobustPrimary

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

theorem second_grid (hN : 0 < N) (hr : 0 < r) (hu : r ≤ 0.005)
    (hx : x ∈ Q m) (hh : manyBits r x) (hf : fewMiddle r x) :
    ∃ Y : Fin m → Mesh N, gridSafe r x Y (lowBits r x) ∧
    (∀ i ∈ lowBits r x, (Y i).2.val = 0) ∧ (∀ i ∉ lowBits r x, meshLevel (Y i) = 1) := by
  let Y : Fin m → Mesh N := fun i =>
    (nearestWord x i,if i ∈ lowBits r x then 0 else Fin.last N)
  have h0 (i) (hi : i ∈ lowBits r x) : (Y i).2.val = 0 := by simp only [Y,ite_eq_left hi];rfl
  have h1 (i) (hi : i ∉ lowBits r x) : meshLevel (Y i) = 1 := by
    simp only [Y,ite_eq_right hi];exact mesh_endpoint hN _
  have hv (i) : x i = meshSign (Y i).1 * |x i| := nearest_entry x i
  have hm (i) : |x i| ≤ 1 := by simpa using hx i
  have hl (i) (hi : i ∈ lowBits r x) : meshLevel (Y i) = 0 := by simp [meshLevel,h0 i hi]
  have hh' (i) (hi : i ∉ activeBits r x) : meshLevel (Y i) = 1 := by
    apply h1
    simp only [in_low,not_le]
    linarith [lt_of_not_ge (mt in_active.mpr hi)]
  refine ⟨Y,⟨?_,?_,?_,hv,?_,hh'⟩,h0,h1⟩
  · have hcard : (activeBits r x).card ≤ (middleBits r x).card + (lowBits r x).card :=
      by
        have hh := Finset.card_le_card (show activeBits r x ∩ lowBits r x ⊆ lowBits r x from Finset.inter_subset_right)
        have hu := Finset.card_inter_add_card_sdiff (activeBits r x) (lowBits r x)
        unfold middleBits;omega
    have hcard' : ((activeBits r x).card:ℝ) ≤ (middleBits r x).card + ((lowBits r x).card:ℝ) :=
      by exact_mod_cast hcard
    unfold manyBits at hh
    unfold fewMiddle at hf
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  · intro i hi
    rw [hl i hi];linarith
  · have hc (i) : |x i - meshValue (Y i)| ≤ r + if i ∈ middleBits r x then 1 else 0 := by
      rw [mesh_abs_shift (hv i)]
      by_cases hi : i ∈ lowBits r x
      · rw [hl i hi,sub_zero,abs_abs];split <;> linarith [in_low.mp hi]
      rw [h1 i hi,abs_of_nonpos (sub_nonpos.mpr (hm i))]
      split
      · linarith [abs_nonneg (x i)]
      rename_i hn
      have hi' : i ∉ activeBits r x := fun h => hn (Finset.mem_sdiff.mpr ⟨h,hi⟩)
      linarith [lt_of_not_ge (mt in_active.mpr hi')]
    apply (Finset.sum_le_sum (fun i _ => hc i)).trans
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_one]
    unfold fewMiddle at hf
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  intro i
  by_cases hi : i ∈ lowBits r x
  · exact Or.inl (in_low.mp hi)
  exact Or.inr (by rw [h1 i hi];exact hm i)

end NearCube
