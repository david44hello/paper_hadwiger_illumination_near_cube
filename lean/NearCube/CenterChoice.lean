-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.GreedyCenters
public import NearCube.GreedyInitial
public import NearCube.FairCount

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {p q : Bool} {r l : ℝ}

variable {w u : Word m} {S : Finset (Word m)} {h c β : ℝ}

variable {G : Finset (Fin m → Mesh N)} {C : Finset (Word m)}

/-- A set of separated centers, the (possibly empty) omitted label and the
magnitude indices for every sign. Only those on retained centers matter. -/
structure GridCenters (m : ℕ) where
  centers : Finset (Word m)
  omitted : Finset (Word m)
  draw : Word m → Levels m (4*m)

def chosenCenters (a h L β : ℝ) (S : Finset (Word m)) (P : GridCenters m) : Prop :=
  P.centers ⊆ S ∧ separated 5 P.centers ∧ P.omitted ⊆ P.centers ∧
  P.omitted.card = (if S.Nonempty then 1 else 0) ∧
  ∀ Y : Fin m → Mesh (4*m), ∀ t, fairWindow a h L t Y → β ≤ sideEvent t Y S →
    ∃ w ∈ P.centers, w ∉ P.omitted ∧ sideHit a Y w (P.draw w)

theorem centers_exist (hh : 0 < h) (hu : h ≤ 1) (hL : h ≤ L) (hβ : 0 < β)
    (a : ℝ) : ∀ᶠ m : ℕ in atTop, ∀ S : Finset (Word m), ∃ P, chosenCenters a h L β S P := by
  filter_upwards [fair_abundance hh hu hL hβ a,eventually_ge_atTop (11:ℕ)] with m hm hdim
  intro S
  have hn : 0 < 4*m := by omega
  rcases S.eq_empty_or_nonempty with hs|hs
  · subst S
    refine ⟨⟨∅,∅,fun _ _ => 0⟩,Finset.Subset.refl _,by simp [separated],
      Finset.Subset.refl _,by simp,?_⟩
    intro Y t hw he
    simp [sideEvent] at he
    exact (hβ.not_ge he).elim
  obtain ⟨u,hu'⟩ := hs
  let G := Finset.univ.filter fun Y : Fin m → Mesh (4*m) =>
    ∃ t, fairWindow a h L t Y ∧ β ≤ sideEvent t Y S
  have hg (Y) (hy : Y ∈ G) : 500*(m:ℝ)^6 ≤ ∑ w ∈ S, sideSuccess a L Y w := by
    obtain ⟨t,ht,he⟩ := (Finset.mem_filter.mp hy).2
    exact hm Y t ht S he
  have hr : missRisk a L G (outsideFour S u) < 1 :=
    risk_small hdim G (sideSuccess a L) (fun Y w => (side_success_mem hn a L Y w).2) hg u
  obtain ⟨C,hC,hc,A,hA⟩ := greedy_centers hn hr
  refine ⟨⟨insert u C,{u},A⟩,Finset.insert_subset hu' (hC.trans (Finset.filter_subset _ _)),
    separated_insert_five hc hC,Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),
    by simp [show S.Nonempty from ⟨u,hu'⟩],?_⟩
  intro Y t hw he
  obtain ⟨w,hw',hhit⟩ := hA Y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,hw,he⟩)
  have hn' : w ≠ u := by
    intro he'
    have h1 := (Finset.mem_filter.mp (hC hw')).2
    simp [he',hammingDist_self] at h1
  exact ⟨w,Finset.mem_insert_of_mem hw',by simpa using hn',hhit⟩

end NearCube
