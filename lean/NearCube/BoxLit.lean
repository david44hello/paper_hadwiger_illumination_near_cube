-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.BoxAdvance
public import NearCube.AdvanceEntry
public import NearCube.Ordinary

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

def boxLit (F U : Set (Euc m)) (x : Euc m) (ρ : ℝ) : Prop :=
  ∃ d ∈ U, d ≠ 0 ∧ ∃ s : ℝ, 0 < s ∧ box (x - s • d) ρ ⊆ F

variable {U : Set (Euc m)}

theorem box_lit_mono (hx : boxLit F U x ρ) (h : ε ≤ ρ) : boxLit F U x ε := by
  obtain ⟨d,hd,hn,s,hs,hb⟩ := hx
  exact ⟨d,hd,hn,s,hs,fun y hy => hb (fun i => (hy i).trans h)⟩

theorem box_lit_illuminates (hx : boxLit F U x ρ) (hr : 0 < ρ) :
    ∃ d ∈ U, Illuminates F (-d) x := by
  obtain ⟨d,hd,hn,s,hs,hb⟩ := hx
  refine ⟨d,hd,neg_ne_zero.mpr hn,s,hs,?_⟩
  rw [smul_neg,← sub_eq_add_neg]
  exact interior_mono hb (strict_box_mem_interior (by intro i;simpa using hr))

theorem box_lit_step (hr : 0 < r) (hu : r ≤ 0.005)
    (hf : Convex ℝ F) (hq : q ∈ F) (he : ∀ i, |q i - z i| ≤ ρ)
    (hρ : 0 ≤ ρ) (hx : boxLit F U (advance r x z) (2*ρ)) : boxLit F U x ρ := by
  obtain ⟨d,hd,hn,s,hs,hb⟩ := hx
  exact ⟨d,hd,hn,_,div_pos hs (by positivity : 0 < 1+r/8),box_advance hr hu hf hq he hρ hb⟩

end NearCube
