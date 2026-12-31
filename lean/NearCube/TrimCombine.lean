-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TrimEvent
public import NearCube.TrimPrice
public import NearCube.TrimSizes
public import NearCube.TrimOrder
public import NearCube.TrimTop

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {w : Fin n → ℝ} {δ q p u : ℝ}

/-- When neither the baseline nor the bound T ≤ r suffices, count a
family of samples in the next layer with a fixed number of light entries. -/
theorem trim_combine (h : CapLayer n r p δ u) (hw : RareCap n r δ q w)
    (hu : u ≤ 24*q) (hbig : 200*u < δ) (ht : 262144*q < (r:ℝ)*δ) :
    ∃ j : ℕ, 1 ≤ j ∧ (δ/256)^j ≤ (j:ℝ)*q*p ∧ (j:ℝ)*δ ≤ 131072*q := by
  obtain ⟨m,l,hm,hl,h1,h2,h3,h4,h5⟩ := trim_sizes h hu hw.small
  let S : Sample n := Finset.univ
  have hs : S.card = n := Finset.card_fin _
  obtain ⟨H,hH,hc,hmax⟩ := trim_order S (fun i => -w i) (m := m) (by omega)
  let P := S \ H
  have hp : P.card = n-m := by rw [show P = S \ H from rfl,
    Finset.card_sdiff_of_subset hH,hs,hc]
  have hP : 4*r*(n-P.card) ≤ n :=
    (Nat.mul_le_mul_left _ (show n-P.card ≤ m+l by omega)).trans h2
  obtain ⟨_,hne,_⟩ := trim_degree h hP
  obtain ⟨μ,hμ⟩ := sample_mean w P hne
  have hmax' : ∀ i ∈ H, ∀ j ∈ P, w j ≤ w i :=
    fun i hi j hj => neg_le_neg_iff.mp (hmax i hi j hj)
  have htotal : sampleSum w S = S.card := by rw [hs]; exact hw.total
  obtain ⟨_,hμ',hb⟩ := trim_top S H w hH htotal hw.nonneg hmax' hμ hne h.hr
    (by rwa [hs,hc])
  obtain ⟨hd,hv⟩ := trim_first h hw hP hμ hμ' hb
  obtain ⟨L,hL,hc',hmin⟩ := trim_order P w (m := l) (by omega)
  have hO : 4*r*(n-(P \ L).card) ≤ n := by
    rw [Finset.card_sdiff_of_subset hL,hp,hc',show n-(n-m-l) = m+l by omega]
    exact h2
  have hlight := trim_light h hw hO hL (by rwa [hc']) hmin hμ hμ' hb
  obtain ⟨j,hj,hj',hjl,ha,he⟩ := trim_sample_size h h4 hd hbig ht
  have hevent := trim_event h hw hO hμ' hμ hv (by omega) (by rwa [hc']) hlight hj hj' ha
  rw [hc'] at hevent
  exact ⟨j,hj,trim_price h hw h4 hj hj' hjl he hevent,he⟩

end NearCube
