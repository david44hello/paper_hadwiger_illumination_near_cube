-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.GreedyStep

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

theorem separated_insert_five (hc : separated 5 C) (hu : C ⊆ outsideFour S w) :
    separated 5 (insert w C) := by
  intro x hx y hy he
  rcases Finset.mem_insert.mp hx with hxw|hx' <;>
    rcases Finset.mem_insert.mp hy with hyw|hy'
  · exact False.elim (he (hxw.trans hyw.symm))
  · rw [hxw,hammingDist_comm]
    exact (Finset.mem_filter.mp (hu hy')).2
  · rw [hyw]
    exact (Finset.mem_filter.mp (hu hx')).2
  exact hc _ hx' _ hy' he

theorem greedy_centers (hN : 0 < N) (hh : missRisk a L G S < 1) :
    ∃ C ⊆ S, separated 5 C ∧ ∃ A : Word m → Levels m N,
      ∀ Y ∈ G, ∃ w ∈ C, sideHit a Y w (A w) := by
  induction S using Finset.strongInductionOn generalizing G with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|hs
    · subst S
      have he : G = ∅ := by
        simp [missRisk,centerRisk] at hh
        exact hh
      exact ⟨∅,Finset.Subset.refl _,by simp [separated],fun _ _ => 0,by simp [he]⟩
    obtain ⟨w,hw,A,hA⟩ := miss_step hN hs a L G
    have ho : w ∉ outsideFour S w := by simp [outsideFour,hammingDist_self]
    have hsub : outsideFour S w ⊂ S :=
      ⟨Finset.filter_subset _ _,fun h => ho (h hw)⟩
    obtain ⟨C,hC,hc,B,hB⟩ := ih _ hsub (hA.trans_lt hh)
    refine ⟨insert w C,Finset.insert_subset hw (hC.trans hsub.1),separated_insert_five hc hC,
      Function.update B w A,?_⟩
    intro Y hY
    by_cases he : sideHit a Y w A
    · exact ⟨w,Finset.mem_insert_self _ _,by simpa using he⟩
    obtain ⟨u,hu,hh'⟩ := hB Y (Finset.mem_filter.mpr ⟨hY,he⟩)
    have hn : u ≠ w := by rintro rfl; exact ho (hC hu)
    exact ⟨u,Finset.mem_insert_of_mem hu,by simpa [hn] using hh'⟩

end NearCube
