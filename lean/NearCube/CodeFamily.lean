-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeLower
public import NearCube.PairsExact

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m h a q k : ℕ} {S U : Finset (Word m)} {F : Set (Euc m)}
  {G : Finset (Word m) → Prop}

structure CodingFamily (G : Finset (Word m) → Prop) (a : ℕ) : Prop where
  bound : a ≤ 2^(m-1)
  independent : ∀ S, G S → a ≤ maxSeparated 2 S
  exampleBody : ∃ F : Set (Euc m), flatExample F ∧ G (absent F) ∧
    illuminationNumber F + a = 2^m + min (a/m) (codeSize (m-1))

theorem independent_subset (h : a ≤ maxSeparated 2 S) :
    ∃ U ⊆ S, separated 2 U ∧ U.card = a := by
  have he : separated 2 (∅ : Finset (Word m)) := fun v hv => (Finset.notMem_empty v hv).elim
  have hn : (S.powerset.filter (separated 2)).Nonempty :=
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _,he⟩⟩
  obtain ⟨V,hV,heq⟩ := Finset.exists_mem_eq_sup _ hn Finset.card
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hV
  obtain ⟨U,hU,hc⟩ := Finset.exists_subset_card_eq (h.trans heq.le)
  exact ⟨U,hU.trans (Finset.mem_powerset.mp h1),fun v hv w hw => h2 v (hU hv) w (hU hw),hc⟩

theorem family_pair (hm : 3 ≤ m) (ha : a ≤ 2^(m-1)) (hh : a ≤ h) (hu : h ≤ 2*a) :
    CodingFamily (codePair m h a) a := by
  obtain ⟨F,hF,h1,h2,h3⟩ := lower_code hm ha hh hu
  exact ⟨ha,fun _ hs => hs.2.ge, F,hF,⟨h1,h2⟩,h3⟩

theorem family_alpha (hm : 3 ≤ m) (ha : a ≤ 2^(m-1)) :
    CodingFamily (codeAlpha m a) a := by
  obtain ⟨F,hF,_,h2,h3⟩ := lower_code hm ha (le_refl a) (by omega)
  exact ⟨ha,fun _ hs => ge_of_eq hs, F,hF,h2,h3⟩

theorem family_count (hm : 3 ≤ m) (hh : h ≤ 2^m) :
    CodingFamily (codeCount m h) ((h+1)/2) := by
  have hp : 2^m = 2 * (2:ℕ)^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have ha : (h+1)/2 ≤ 2^(m-1) := by omega
  obtain ⟨F,hF,h1,_,h3⟩ := lower_code hm ha (h := h) (by omega) (by omega)
  refine ⟨ha,?_,F,hF,h1,h3⟩
  intro S hs
  change S.card = h at hs
  have := (independence_bounds (by omega : 1 ≤ m) S).1
  omega

theorem family_parity (hm : 3 ≤ m) (c : Bool) :
    CodingFamily (codeParity m c) (2^(m-1)) := by
  obtain ⟨F,hF,h1,h2⟩ := parity_example hm
    (min_le_right (2^(m-1)/m) (codeSize (m-1))) c
  refine ⟨le_refl _,?_,F,hF,h1,?_⟩
  · intro S hs
    change S = colorClass m c at hs
    subst S
    rw [← color_card (by omega : 1 ≤ m) c]
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),color_separated _⟩)
  have hp : 2^m = 2 * (2:ℕ)^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  omega

end NearCube
