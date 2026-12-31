-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.GapFamily
public import NearCube.NearSlice
public import NearCube.NearSmall
public import NearCube.BoxLit
public import NearCube.ClipBox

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

theorem GapFamily.dichotomy (f : GapFamily g K T χ P) {Y : Fin m → Mesh (4*m)} (hp : p ∈ unitCube n)
    (hx : x ∈ Q m) (hy : gridSafe g.r x Y H) :
    boxLit (sliceAt K p) (gapPool g.r T P p) x (g.r^2/4) ∨
      ∃ t ∈ Icc g.h g.L, nearLaw (sliceAt K p) (sideLaw t Y) g.ε := by
  have hm := f.dim
  have hN : 0 < 4*m := by omega
  obtain ⟨t,hw⟩ := g.window hN f.ready.mesh' Y (grid_rich hN g.pos hy)
  have ht := g.hpos.le.trans hw.1.1
  by_cases he : ∃ b, trialAgrees b p ∧ g.β ≤ sideEvent t Y (gapMissing K T χ b)
  · obtain ⟨b,hb,hs⟩ := he
    obtain ⟨w,hc,ho,hit⟩ := (f.chosen b).2.2.2.2 Y t hw hs
    exact Or.inl ⟨_,⟨b,hb,gap_center_mem hc ho⟩,clip_ne hm g.pos _,1-g.r,
      by linarith [g.small],(clip_box hN g.pos g.small g.room g.alphaUpper
        (div_nonneg f.tpos.le (by norm_num)) f.delta hx hy hit).trans (f.slice hp)⟩
  push Not at he
  refine Or.inr ⟨t,hw.1,near_slice f.convex hp ?_⟩
  obtain ⟨hsize,herr⟩ := f.ready.many hy.1
  intro b hb
  apply near_small_mass (f.slice_convex _) (f.zero (cubeCorner_mem_unitCube b)) f.tpos
    hN ht g.floor_pos (fun i hi => fair_active hN g.hpos hw.1 (half_pos g.pos)
      (hy.2.1 i hi)) (Finset.card_pos.mp (by omega : 0 < H.card)) (he b hb).le
  linarith [f.tsmall,g.cost,g.epos]

end NearCube
