-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EqualCompact
public import NearCube.JointClosed
public import NearCube.JointExtract
public import NearCube.EqualChain
public import NearCube.EqualNear
public import NearCube.EqualRescale
public import NearCube.EqualSum
public import NearCube.FaceLoss
public import NearCube.OuterAverage
public import NearCube.ParityChoice
public import NearCube.ParityClash
public import NearCube.ParityBound
public import NearCube.BiasCard
public import NearCube.BiasRescale

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ} {H : Finset (Fin m)} {y : Euc m} {b v : Word m}
  {u : Coords m} {a : Word m → Coords m}

/-- A reciprocal constraint on adjacent signs is used here in its additive form. -/
def edgeInequality (m k : ℕ) : Prop :=
  ∀ (H : Finset (Fin m)), H.card = k → ∀ (y : Euc m) (a : Word m → Coords m),
    joint k y a → ∀ i ∈ H, ∀ v : Word m,
    shape H v (a v) → shape H (flipAt v i) (a (flipAt v i)) →
    loss (a v) y = k → loss (a (flipAt v i)) y = k →
    4 ≤ |a v i| + |a (flipAt v i) i| ∧
      (|a v i| + |a (flipAt v i) i| = 4 → |a v i| = 2)

theorem joint_class (hk : 2 ≤ k) (hm : m = 3*k) (he : edgeInequality m k)
    (H : Finset (Fin m)) (b : Word m) (y : Euc m) (a : Word m → Coords m)
    (hH : H.card = k) (hy : y ∈ unitCube m) (hb : atEnds H b y) (hj : joint k y a)
    (ha : ∀ v, ‖a v‖ = 1 ∧ 0 ≤ form (a v) (diagonal v)) :
    ∀ v, outerMatch H b v → 0 < loss (a v) y ∧ exactShape H v (scaleForm k y (a v)) := by
  have hk' : 1 ≤ k := by omega
  let A : Word m → Coords m := fun v => scaleForm k y (a v)
  have hlocal (v : Word m) (hv : outerMatch H b v) (hn : nearby y v) :
      0 < loss (a v) y ∧ (∀ i ∈ H, y i = 1/2) ∧ shape H v (A v) ∧ loss (A v) y = k := by
    obtain ⟨hl,heq⟩ := outer_average hk' hm hH (joint_loss hj v)
    have hne : a v ≠ 0 := by
      intro h
      have := (ha v).1
      simp [h] at this
    obtain ⟨hp,hf,ho,hi⟩ := equal_chain hk' hm hH hy hb hn hv hne (ha v).2 hl
    exact ⟨hp, equal_rescale hk' hp hf (heq ho).1 (heq ho).2 hi⟩
  obtain ⟨⟨v,hv,hn⟩,hnear⟩ := near_outer hy hb
  have hall (w) (hw : outerMatch H b w) :=
    hlocal w hw (hnear (hlocal v hv hn).2.1 w hw)
  have hshape := fun w hw => (hall w hw).2.2.1
  have hsum : ∀ w, outerMatch H b w → exactShape H w (A w) := by
    apply equal_sum hm hH b hshape
    intro w hw i hi
    have hflip : outerMatch H b (flipAt w i) := by
      intro l hl
      have hne : l ≠ i := fun h => hl (h.symm ▸ hi)
      simpa [flipAt,hne] using hw l hl
    exact he H hH y A (scale_joint hy hj) i hi w (hshape w hw) (hshape _ hflip)
      (hall w hw).2.2.2 (hall _ hflip).2.2.2
  exact fun w hw => ⟨(hall w hw).1, hsum w hw⟩

theorem parity_of_edges (hk : 2 ≤ k) (hm : m = 3*k) (he : edgeInequality m k) (p : Fin m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, universal (faceFamily m k) (Finset.univ.image (bias p ε)) ∧
      (Finset.univ.image (bias p ε)).card = 2^m := by
  have hnear := equal_compact k p (joint_closed k m) (joint_class hk hm he)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hnear, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with ε hc hε hε'
  change 0 < ε at hε
  change ε < 1 at hε'
  refine ⟨?_,bias_card p hε hε'⟩
  by_contra hf
  have hk' : 1 ≤ k := by omega
  obtain ⟨H,b,y,a,hH,hy,hb,hj,ha⟩ := joint_extract hk' hm p ε hε hε' hf
  have hclose := hc H b y a hH hy hb hj ha
  have hs : 2 ≤ H.card := by omega
  let e : Coords m := fun i => 1/2 - y i
  apply bias_clash (a := fun v => scaleForm k y (a v)) hs p hε b e
    (parity_choice hs b e) (fun v hv => (hclose v hv).2)
  intro v hv
  have hl := joint_loss (scale_joint hy hj) v
  exact bias_bound hb hv p ε (outer_average hk' hm hH hl).1
    (bias_rescale hk' hy ε p (ha v).2)

end NearCube
