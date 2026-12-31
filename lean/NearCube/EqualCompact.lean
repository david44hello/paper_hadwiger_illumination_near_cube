-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EqualData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ} {H : Finset (Fin m)} {y : Euc m} {b v : Word m}
  {u : Coords m} {a : Word m → Coords m}

private lemma compact_implication {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : ℝ → X → Prop) (G : X → Prop)
    (hF : IsClosed {z : ℝ × X | F z.1 z.2})
    (hG : IsOpen {x : X | G x})
    (hzero : ∀ x, F 0 x → G x) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x, F t x → G x := by
  let B := {z : ℝ × X | F z.1 z.2 ∧ ¬ G z.2}
  have hB : IsClosed B :=
    hF.inter (hG.isClosed_compl.preimage continuous_snd)
  have hfst : IsClosedMap (Prod.fst : ℝ × X → ℝ) := by
    apply isClosedMap_fst_of_compactSpace
  have hmem : (0 : ℝ) ∈ (Prod.fst '' B)ᶜ := by
    rintro ⟨⟨t, x⟩, ⟨hf, hg⟩, ht⟩
    change t = 0 at ht
    subst t
    exact hg (hzero x hf)
  filter_upwards [(hfst B hB).isOpen_compl.mem_nhds hmem] with t ht
  intro x hf
  by_contra hg
  exact ht ⟨(t, x), ⟨hf, hg⟩, rfl⟩

private lemma closed_all {X ι : Type*} [TopologicalSpace X]
    {P : X → ι → Prop} (h : ∀ i, IsClosed {x : X | P x i}) :
    IsClosed {x : X | ∀ i, P x i} := by
  have he : {x : X | ∀ i, P x i} = ⋂ i, {x : X | P x i} := by
    ext x
    simp
  rw [he]
  exact isClosed_iInter h

private lemma continuous_euc_entry (i : Fin m) :
    Continuous (fun x : Euc m => x i) := by
  let L : Euc m →ₗ[ℝ] ℝ :=
    { toFun := fun x => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.continuous_of_finiteDimensional

private lemma bias_at_zero (p : Fin m) (w : Word m) :
    bias p 0 w = diagonal w := by
  ext i
  change (1 + if i = p then (0 : ℝ) * paritySign w else 0) * diagonal w i =
    diagonal w i
  simp

private lemma closed_witnesses {X : Type*} [TopologicalSpace X]
    (p : Fin m) (H : Finset (Fin m)) (b : Word m)
    (hc : IsClosed {t : Euc m × (Word m → Coords m) | joint k t.1 t.2})
    {Y : X → Euc m} {A : X → Word m → Coords m}
    (hY : Continuous Y) (hA : Continuous A) :
    IsClosed {z : ℝ × X | atEnds H b (Y z.2) ∧ joint k (Y z.2) (A z.2) ∧
      ∀ w, 0 ≤ form (A z.2 w) (bias p z.1 w)} := by
  have hy : Continuous (fun z : ℝ × X => Y z.2) :=
    hY.comp continuous_snd
  have ha : Continuous (fun z : ℝ × X => A z.2) :=
    hA.comp continuous_snd
  have he : IsClosed {z : ℝ × X | atEnds H b (Y z.2)} := by
    unfold atEnds
    apply closed_all
    intro i
    by_cases hi : i ∈ H
    · simp [hi]
    · simp only [hi, not_false_eq_true, true_implies]
      exact isClosed_eq ((continuous_euc_entry i).comp hy) continuous_const
  have hj : IsClosed {z : ℝ × X | joint k (Y z.2) (A z.2)} :=
    hc.preimage (hy.prodMk ha)
  have hd : IsClosed {z : ℝ × X |
      ∀ w, 0 ≤ form (A z.2 w) (bias p z.1 w)} := by
    apply closed_all
    intro w
    have hw : Continuous (fun z : ℝ × X => A z.2 w) :=
      (continuous_apply w).comp ha
    apply isClosed_le continuous_const
    simp only [form_apply]
    apply continuous_finsetSum
    intro i _
    have hui : Continuous (fun z : ℝ × X => A z.2 w i) :=
      (continuous_apply i).comp hw
    have hdi : Continuous (fun z : ℝ × X => bias p z.1 w i) := by
      change Continuous (fun z : ℝ × X =>
        (1 + if i = p then z.1 * paritySign w else 0) * diagonal w i)
      by_cases hi : i = p
      · simp only [if_pos hi]
        fun_prop
      · simp only [if_neg hi]
        exact continuous_const
    exact hui.mul hdi
  exact he.inter (hj.inter hd)

private lemma open_estimate {X : Type*} [TopologicalSpace X]
    (k : ℕ) (i : Fin m) (d c : ℝ)
    {Y : X → Euc m} {U : X → Coords m}
    (hY : Continuous Y) (hU : Continuous U) :
    IsOpen {x : X | 0 < loss (U x) (Y x) ∧
      |scaleForm k (Y x) (U x) i * d - c| < 1/10} := by
  have hl : Continuous (fun x => loss (U x) (Y x)) := by
    unfold loss
    apply continuous_finsetSum
    intro j _
    have huj : Continuous (fun x => U x j) :=
      (continuous_apply j).comp hU
    have hyj : Continuous (fun x => Y x j) :=
      (continuous_euc_entry j).comp hY
    exact (huj.max continuous_const).sub (huj.mul hyj)
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨hp, hb⟩ := hx
  have hi : Continuous (fun z => U z i) :=
    (continuous_apply i).comp hU
  have hdiv : ContinuousAt (fun z => (k : ℝ) / loss (U z) (Y z)) x :=
    continuousAt_const.div hl.continuousAt (ne_of_gt hp)
  have hs : ContinuousAt (fun z => scaleForm k (Y z) (U z) i) x := by
    change ContinuousAt (fun z => ((k : ℝ) / loss (U z) (Y z)) * U z i) x
    exact hdiv.mul hi.continuousAt
  have he : ContinuousAt
      (fun z => |scaleForm k (Y z) (U z) i * d - c|) x :=
    ((hs.mul continuousAt_const).sub continuousAt_const).abs
  have hpos : {z : X | 0 < loss (U z) (Y z)} ∈ 𝓝 x :=
    (hl.tendsto x) (Ioi_mem_nhds hp)
  have hbound : {z : X | |scaleForm k (Y z) (U z) i * d - c| < 1/10} ∈ 𝓝 x :=
    he (Iio_mem_nhds hb)
  exact inter_mem hpos hbound

theorem equal_compact (k : ℕ) (p : Fin m)
    (hc : IsClosed {t : Euc m × (Word m → Coords m) | joint k t.1 t.2})
    (heq : ∀ (H : Finset (Fin m)) (b : Word m) (y : Euc m) (a : Word m → Coords m),
      H.card = k → y ∈ unitCube m → atEnds H b y → joint k y a →
      (∀ v, ‖a v‖ = 1 ∧ 0 ≤ form (a v) (diagonal v)) →
      ∀ v, outerMatch H b v → 0 < loss (a v) y ∧ exactShape H v (scaleForm k y (a v))) :
    ∀ᶠ ε : ℝ in 𝓝 0,
    ∀ (H : Finset (Fin m)) (b : Word m) (y : Euc m) (a : Word m → Coords m),
      H.card = k → y ∈ unitCube m → atEnds H b y → joint k y a →
      (∀ v, ‖a v‖ = 1 ∧ 0 ≤ form (a v) (bias p ε v)) →
      ∀ v, outerMatch H b v → 0 < loss (a v) y ∧ ∀ i,
        |scaleForm k y (a v) i * diagonal v i - (if i ∈ H then 2 else -1)| < 1/10 := by
  let S : Set (Coords m) := {u | ‖u‖ = 1}
  have hS : IsCompact S := by
    have he : S = Metric.sphere (0 : Coords m) 1 := by
      ext u
      simp [S, Metric.mem_sphere, dist_zero_right]
    rw [he]
    exact isCompact_sphere _ _
  have hCube : IsCompact (unitCube m) := (unit_meets_faces m k).1
  letI : CompactSpace ↥S := isCompact_iff_compactSpace.mp hS
  letI : CompactSpace ↥(unitCube m) := isCompact_iff_compactSpace.mp hCube
  let X := ↥(unitCube m) × (Word m → ↥S)
  let Y : X → Euc m := fun x => x.1.val
  let A : X → Word m → Coords m := fun x w => (x.2 w).val
  have hY : Continuous Y := continuous_subtype_val.comp continuous_fst
  have hA : Continuous A := by
    apply continuous_pi
    intro w
    have hsnd : Continuous (fun x : X => x.2) := continuous_snd
    have hw : Continuous (fun x : X => x.2 w) :=
      (continuous_apply w).comp hsnd
    exact continuous_subtype_val.comp hw
  let F (H : Finset (Fin m)) (b : Word m) (ε : ℝ) (x : X) : Prop :=
    atEnds H b (Y x) ∧ joint k (Y x) (A x) ∧
      ∀ w, 0 ≤ form (A x w) (bias p ε w)
  let G (H : Finset (Fin m)) (v : Word m) (i : Fin m) (x : X) : Prop :=
    0 < loss (A x v) (Y x) ∧
      |scaleForm k (Y x) (A x v) i * diagonal v i -
        (if i ∈ H then 2 else -1)| < 1/10
  have hall : ∀ᶠ ε : ℝ in 𝓝 0,
      ∀ (H : Finset (Fin m)) (b v : Word m) (i : Fin m),
        H.card = k → outerMatch H b v →
        ∀ x : X, F H b ε x → G H v i x := by
    refine Filter.eventually_all.mpr fun H => ?_
    refine Filter.eventually_all.mpr fun b => ?_
    refine Filter.eventually_all.mpr fun v => ?_
    refine Filter.eventually_all.mpr fun i => ?_
    by_cases h : H.card = k ∧ outerMatch H b v
    · have hF : IsClosed {z : ℝ × X | F H b z.1 z.2} :=
        closed_witnesses p H b hc hY hA
      have hu : Continuous (fun x : X => A x v) :=
        (continuous_apply v).comp hA
      have hG : IsOpen {x : X | G H v i x} :=
        open_estimate k i (diagonal v i) (if i ∈ H then 2 else -1) hY hu
      have hzero : ∀ x : X, F H b 0 x → G H v i x := by
        intro x hx
        have hunit : ∀ w, ‖A x w‖ = 1 ∧ 0 ≤ form (A x w) (diagonal w) := by
          intro w
          refine ⟨(x.2 w).property, ?_⟩
          simpa only [bias_at_zero] using hx.2.2 w
        obtain ⟨hl, hs⟩ :=
          heq H b (Y x) (A x) h.1 x.1.property hx.1 hx.2.1 hunit v h.2
        refine ⟨hl, ?_⟩
        rw [hs i, sub_self, abs_zero]
        norm_num
      exact (compact_implication (F H b) (G H v i) hF hG hzero).mono
        (fun _ ht _ _ => ht)
    · exact Filter.Eventually.of_forall fun _ hH hv =>
        (h ⟨hH, hv⟩).elim
  filter_upwards [hall] with ε hε
  intro H b y a hH hy hend hj ha v hv
  let x : X := (⟨y, hy⟩, fun w => ⟨a w, (ha w).1⟩)
  have hf : F H b ε x := ⟨hend, hj, fun w => (ha w).2⟩
  exact ⟨(hε H b v p hH hv x hf).1,
    fun i => (hε H b v i hH hv x hf).2⟩

end NearCube
