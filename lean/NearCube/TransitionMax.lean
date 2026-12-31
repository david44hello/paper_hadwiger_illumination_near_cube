-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TransitionAbundance
public import NearCube.TransitionSwap
public import NearCube.TransitionCandidates
public import NearCube.TransitionDegree

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

theorem crowded_max (hm : 1 ≤ m) (hn : 100*m^2 ≤ n) (hk : k < n)
    (hc : crowded S k m) (hh : 2*k < S.card) : maxSeparated 2 S = k+1 := by
  have hl : 4*m+2 ≤ n := by nlinarith
  have hp := (independence_bounds (by omega : 1 ≤ n) S).1
  have hi : k+1 ≤ maxSeparated 2 S := by omega
  obtain ⟨U,hU,hu,he⟩ := independent_subset hi
  obtain ⟨w,hw⟩ := hc U hU hu (by omega)
  have hle : (U ∩ flipSet w).card ≤ U.card := Finset.card_le_card Finset.inter_subset_left
  by_contra hne
  obtain ⟨B,hB,hb,hmax⟩ := independent_subset (le_refl (maxSeparated 2 S))
  obtain ⟨c,hc'⟩ := hc B hB hb (by omega)
  have hb' := crowded_center hc hB hb (by omega) hk (by omega) hc'
  obtain ⟨E,hE,he',hd⟩ := exchange_candidates (by omega) hB hb hmax c
  obtain ⟨A,hA,ha,ha',hu'⟩ := dense_layer hm hn (show n ≤ E.card + 10*m by omega)
    c (fun x hx => (hd x hx).1)
  obtain ⟨D,hD,hd',hcard,hdg⟩ := layer_swap_leaves hB hb (hA.trans hE)
    (fun x hx => hd x (hA hx)) hu'
  have := crowded_gap (c := c) hc hD hd' (by omega) hk (by omega) (by omega)
  omega

structure CenterChoice (S B : Finset (Word n)) (c : Word n) (m : ℕ) : Prop where
  sub : B ⊆ S
  sep : separated 2 B
  full : B.card = maxSeparated 2 S
  small : (B \ flipSet c).card < m
  optimal : ∀ D ⊆ S, separated 2 D → D.card = B.card → (D \ flipSet c).card < m →
    (D \ flipSet c).card ≤ (B \ flipSet c).card

theorem crowded_choice (hn : 2*m+2 ≤ n) (hk : k < n) (hc : crowded S k m)
    (hi : k < maxSeparated 2 S) : ∃ B c, CenterChoice S B c m := by
  obtain ⟨A,hA,ha,he⟩ := independent_subset (le_refl (maxSeparated 2 S))
  obtain ⟨c,hc'⟩ := hc A hA ha (by omega)
  have h := crowded_center hc hA ha (by omega) hk hn hc'
  let F := S.powerset.filter fun X => separated 2 X ∧ X.card = maxSeparated 2 S ∧
    (X \ flipSet c).card < m
  have hA' : A ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA,ha,he,h⟩
  obtain ⟨B,hB,hmax⟩ := Finset.exists_max_image F (fun X => (X \ flipSet c).card) ⟨A,hA'⟩
  obtain ⟨hs,hb,he',hm⟩ := Finset.mem_filter.mp hB
  refine ⟨B,c,Finset.mem_powerset.mp hs,hb,he',hm,?_⟩
  exact fun D hD hd heq hl => hmax D (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hD,hd,heq.trans he',hl⟩)

end NearCube
