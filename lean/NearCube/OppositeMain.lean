-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OppositeKernel
public import NearCube.OppositeMargin
public import NearCube.SavingBounds

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {f g : Word m → Fin m}

variable {y : Euc m} {E : Fin m → ℝ} {δ ε : ℝ} {S : Finset (Fin m)}

theorem middle_depth (hm : m = 3*k) (hH : H.card = k)
    (hbin : ∀ i ∉ H, y i = 0 ∨ y i = 1) :
    freeDepth y ∅ = (k:ℝ) + ∑ i ∈ H, middleError y i := by
  rw [depth_empty,← Finset.sum_add_sum_compl H]
  have ht : ∀ i ∈ Hᶜ, 1/2 - endpointDist (y i) = 1/2 := by
    intro i hi
    rcases hbin i (Finset.mem_compl.mp hi) with h|h <;> norm_num [endpointDist,h]
  rw [Finset.sum_congr rfl ht,Finset.sum_const,nsmul_eq_mul,Finset.card_compl,
    Fintype.card_fin,hH,show m-k = 2*k by omega,Nat.cast_mul,Nat.cast_ofNat]
  unfold middleError
  ring

theorem reserved_three (hk : 31 ≤ k) (hm : m = 3*k) (hd : separated 5 D) :
    reservedPlan k 1 D := by
  obtain ⟨f,hf⟩ := pair_assignment hk hm hd
  obtain ⟨he,he',_⟩ := pair_eta (by omega : 1 ≤ m)
  refine ⟨fun w => {f w},pairEta m,pairEta m,he,by linarith,he,by simp,?_⟩
  intro y hy H hH hbin
  rcases le_total (1/2 + pairEta m) (∑ i ∈ H, middleError y i) with h|h
  · left
    intro A ha
    have ha' : (A.card:ℝ) ≤ 1 := by exact_mod_cast ha
    linarith [depth_remove hy A,middle_depth hm hH hbin]
  right
  obtain ⟨b,hb⟩ := nearest_exists hy
  obtain ⟨S,hs,hc,δ,h0,hlo,hhi,h1⟩ := middle_select hH
    (by unfold pairBits; omega : 1 ≤ pairBits k) (by unfold pairBits; omega) h
  obtain ⟨hd',h2⟩ := pair_margin hk hm rfl h0 h1
  obtain ⟨v,hv,hj,hpos⟩ := pair_preferred (hf b S hc) y
  obtain ⟨hmem,hn⟩ := Finset.mem_sdiff.mp hv
  exact ⟨v,hn,1/2-(δ+pairEta m),by linarith,pair_kernel hy hb hmem hbin hs hj hlo hhi
    he he' h0 hd' hm hH hc hpos h2⟩

/-- Theorem 17.6(b), the complementary pairs at equality m = 3k. -/
theorem saving_three (hk : 31 ≤ k) (hm : m = 3*k) : savingsBounds m k (separated 5) :=
  savings_of_lists (by omega : 1 ≤ k) (by omega)
    (fun _ h v hv w hw hn => le_trans (by decide : 2 ≤ 5) (h v hv w hw hn))
    fun _ h => saves_reserved (by omega) (by omega) le_rfl h (reserved_three hk hm h)

end NearCube
