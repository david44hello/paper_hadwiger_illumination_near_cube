-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.GapDichotomy
public import NearCube.RobustBinary
public import NearCube.FewBox
public import NearCube.AdvanceAll
public import NearCube.OpenServe

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

variable {g : GapData α} {χ : Word n → Bool} {P : Word n → GridCenters m}
  {b : Word n} {U : Set (Euc m)}

theorem GapFamily.progress (f : GapFamily g K T χ P) (hp : p ∈ unitCube n) :
    canAdvance g.r g.L g.ε (sliceAt K p) (gapPool g.r T P p) := by
  intro x hx hh
  have hm := f.dim
  have hN : 0 < 4*m := by omega
  by_cases hf : fewMiddle g.r x
  · obtain ⟨Y,hy,h0,h1⟩ := second_grid hN g.pos g.small hx hh hf
    rcases f.dichotomy hp hx hy with hl|⟨t,ht,hl⟩
    · exact Or.inl hl
    obtain ⟨b,hb⟩ := agrees_exists p
    have hc := f.chosen b
    obtain ⟨w,hw,hs⟩ := few_plain g.pos g.small hx hf f.tiny g.alphaLower
      (f.slice hp) (f.slice_convex p) hc.2.1 hy h0 h1 hN (g.hpos.le.trans ht.1)
      (f.ready.many hy.1).1 g.epos g.esmall hl
    exact Or.inl ⟨_,⟨b,hb,gap_plain_mem hc.2.2.1 hw⟩,signed_ne hm _,0.48,by norm_num,hs⟩
  obtain ⟨Y,hy,hu⟩ := first_grid hN g.pos f.ready.mesh hx hh
  rcases f.dichotomy hp hx hy with hl|⟨t,ht,hl⟩
  · exact Or.inl hl
  have ht0 := g.hpos.le.trans ht.1
  obtain ⟨q,hq,hq'⟩ := near_law_mean hN ht0 (f.slice_convex p) hl
  exact Or.inr ⟨_,q,hq,hq',advance_potential hN g.pos g.small ht0 ht.2 hy hu hx hh hf⟩

theorem GapFamily.many (f : GapFamily g K T χ P) (hp : p ∈ unitCube n)
    (hx : x ∈ Q m) (hh : manyBits g.r x) :
    ∃ d ∈ gapPool g.r T P p, Illuminates (sliceAt K p) (-d) x :=
  advance_end g.pos g.small (f.slice_convex p) (f.progress hp) hx hh g.steps g.reserve

end NearCube
