-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeFamily
public import NearCube.CodeSmall
public import NearCube.CodeTriples

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m h a q k : ℕ} {S U : Finset (Word m)} {F : Set (Euc m)}
  {G : Finset (Word m) → Prop}

theorem edge_bounded (hm : 3 ≤ m) (G : Finset (Word m) → Prop) :
    BddAbove (edgeValues G) := by
  refine ⟨2^m,?_⟩
  rintro n ⟨F,⟨hF,ho,he⟩,_,rfl⟩
  have hs : separated 2 (∅ : Finset (Word m)) := fun v hv => (Finset.notMem_empty v hv).elim
  simpa using covering_upper hm hF ho he (Finset.empty_subset _) hs

theorem edge_attained (hm : 3 ≤ m) (hg : CodingFamily G a) :
    IsGreatest (edgeValues G) (edgeMaximum G) := by
  obtain ⟨F,hF,hg',h⟩ := hg.exampleBody
  have hn : (edgeValues G).Nonempty := ⟨_,F,hF.1,hg',rfl⟩
  exact ⟨Nat.sSup_mem hn (edge_bounded hm G),fun _ h => le_csSup (edge_bounded hm G) h⟩

theorem edge_sandwich (hm : 3 ≤ m) (hg : CodingFamily G a) :
    2^m + min (a/m) (codeSize (m-1)) ≤ edgeMaximum G + a ∧
    edgeMaximum G + a ≤ 2^m + a * coverSize (m-1) / 2^(m-1) ∧
    (a < (m+1)^2/4 → edgeMaximum G + a ≤ 2^m + a/m) := by
  have hopt := edge_attained hm hg
  obtain ⟨F,hF,hG,hv⟩ := hg.exampleBody
  have hle : illuminationNumber F ≤ edgeMaximum G := hopt.2 ⟨F,hF.1,hG,rfl⟩
  refine ⟨by omega,?_⟩
  obtain ⟨B,⟨hb,ho,he⟩,hg',heq⟩ := hopt.1
  obtain ⟨U,hU,hu,hc⟩ := independent_subset (hg.independent _ hg')
  rw [← heq,← hc]
  exact ⟨covering_upper hm hb ho he hU hu,small_code_upper hm hb ho he hU hu⟩

theorem power_quotient (hm : 3 ≤ m) (ha : a ≤ 2^(m-1)) (hk : m = 2^k) :
    a/m ≤ codeSize (m-1) ∧ a * coverSize (m-1) / 2^(m-1) = a/m := by
  obtain ⟨hc,hv⟩ := power_code (show m-1+1 = 2^k by omega)
  rw [Nat.sub_add_cancel (by omega)] at hc hv
  have hp : 0 < coverSize (m-1) := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,zero_mul] at hv
    exact (by positivity : 0 < (2:ℕ)^(m-1)).ne hv
  constructor
  · exact Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self a m).trans (ha.trans_eq hc.symm))
      (by omega)
  rw [← hv,Nat.mul_comm a,Nat.mul_div_mul_left _ _ hp]

theorem edge_exact (hm : 3 ≤ m) (hg : CodingFamily G a)
    (hh : (∃ k : ℕ, m = 2^k) ∨ a < (m+1)^2/4) :
    edgeMaximum G + a = 2^m + a/m := by
  obtain ⟨h1,h2,h3⟩ := edge_sandwich hm hg
  rcases hh with ⟨k,hk⟩|hh
  · obtain ⟨hp,hq⟩ := power_quotient hm hg.bound hk
    rw [min_eq_left hp] at h1
    rw [hq] at h2
    exact le_antisymm h2 h1
  rw [min_eq_left (small_packing hm hh)] at h1
  exact le_antisymm (h3 hh) h1

theorem edge_zero_correction (hm : 3 ≤ m) (hg : CodingFamily G a) (ha : a < m) :
    edgeMaximum G + a = 2^m := by
  have hs : a < (m+1)^2/4 := by
    have h1 : 4*m ≤ (m+1)^2 := by nlinarith
    omega
  simpa [Nat.div_eq_of_lt ha] using edge_exact hm hg (Or.inr hs)

end NearCube
