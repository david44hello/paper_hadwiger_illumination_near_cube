-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.Balance
public import NearCube.SupportCoords

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private lemma separator_as_form (f : Coords n →L[ℝ] ℝ) :
    ∃ v : Euc n, ∀ a : Coords n, f a = form a v := by
  let e (i : Fin n) : Coords n := fun j => if i = j then 1 else 0
  refine ⟨WithLp.toLp 2 (fun i => f (e i)), ?_⟩
  intro a
  have hsum : (∑ i, a i • e i) = a := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [e]
    · intro i _ hij
      simp [e, hij]
    · simp
  calc
    f a = f (∑ i, a i • e i) := congrArg f hsum.symm
    _ = ∑ i, a i * f (e i) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = form a (WithLp.toLp 2 (fun i => f (e i))) := rfl

private lemma form_smul_coeff (c : ℝ) (a : Coords n) (y : Euc n) :
    form (c • a) y = c * form a y := by
  rw [form_apply, form_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro l _
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma normal_of_support {X : Set (Euc n)} {a : Coords n}
    (ha : a ≠ 0) (hx : x ∈ X)
    (hs : ∀ y ∈ K, form a y ≤ form a x)
    {v : Euc n} (hv : 0 ≤ form a v) :
    ∃ b ∈ normals K X, 0 ≤ form b v := by
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hinv : 0 < ‖a‖⁻¹ := inv_pos.mpr hpos
  refine ⟨‖a‖⁻¹ • a, ⟨?_, x, hx, ?_⟩, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hinv.le, inv_mul_cancel₀ hpos.ne']
  · intro y hy
    rw [form_smul_coeff, form_smul_coeff]
    exact mul_le_mul_of_nonneg_left (hs y hy) hinv.le
  · rw [form_smul_coeff]
    exact mul_nonneg hinv.le hv

private lemma nonneg_normal_of_miss {X : Set (Euc n)}
    (hK : IsConvexBody K) (hf : X ⊆ frontier K)
    (hmiss : ∀ v : Euc n, ∃ x ∈ X, ¬ Illuminates K v x)
    {v : Euc n} (hv : v ≠ 0) :
    ∃ a ∈ normals K X, 0 ≤ form a v := by
  obtain ⟨x, hx, hno⟩ := hmiss v
  let w : Word n := fun _ => true
  let m : Coords n := fun l => -v l
  have hw (l : Fin n) : signedVertex w l = 1 := by
    simp [signedVertex, w]
  have heq : inward w m = v := by
    ext l
    change -(signedVertex w l * m l) = v l
    rw [hw, one_mul]
    exact neg_neg (v l)
  have hm : inward w m ≠ 0 := by
    rw [heq]
    exact hv
  have hno' : ¬ Illuminates K (inward w m) x := by
    rw [heq]
    exact hno
  obtain ⟨u, hu, hs, hd⟩ :=
    missed_functional hK (hf hx) hm hno'
  have hsupport : ∀ y ∈ K, form u y ≤ form u x := by
    intro y hy
    apply sub_nonpos.mp
    calc
      form u y - form u x =
          ∑ l, (depth w x l - depth w y l) * u l := by
        rw [form_apply, form_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro l _
        simp only [depth, reflectAt, hw]
        ring
      _ ≤ 0 := hs y hy
  have hvalue : 0 ≤ form u v := by
    apply neg_nonpos.mp
    calc
      -(form u v) = ∑ l, m l * u l := by
        rw [form_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro l _
        change -(u l * v l) = (-v l) * u l
        ring
      _ ≤ 0 := hd
  exact normal_of_support hu hx hsupport hvalue

private lemma nonneg_normal {X : Set (Euc n)}
    (hK : IsConvexBody K) (hf : X ⊆ frontier K)
    (hmiss : ∀ v : Euc n, ∃ x ∈ X, ¬ Illuminates K v x)
    (hn : 1 ≤ n) (v : Euc n) :
    ∃ a ∈ normals K X, 0 ≤ form a v := by
  by_cases hv : v = 0
  · let d : Euc n := WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))
    have hd : d ≠ 0 := by
      intro h
      have he := congrArg (fun t : Euc n => t ⟨0, hn⟩) h
      exact (one_ne_zero : (1 : ℝ) ≠ 0) he
    obtain ⟨a, ha, _⟩ := nonneg_normal_of_miss hK hf hmiss hd
    exact ⟨a, ha, by simp [hv]⟩
  · exact nonneg_normal_of_miss hK hf hmiss hv

theorem normal_hull_zero {X : Set (Euc n)} (hK : IsConvexBody K)
    (hf : X ⊆ frontier K) (hclosed : IsCompact (convexHull ℝ (normals K X)))
    (hmiss : ∀ v : Euc n, ∃ x ∈ X, ¬ Illuminates K v x) (hn : 1 ≤ n) :
    (0 : Coords n) ∈ convexHull ℝ (normals K X) := by
  by_contra hzero
  obtain ⟨f, c, hlt, hc⟩ :=
    geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (normals K X)) hclosed.isClosed hzero
  rw [map_zero] at hc
  obtain ⟨v, hv⟩ := separator_as_form f
  obtain ⟨a, ha, hnonneg⟩ := nonneg_normal hK hf hmiss hn v
  have hamem : a ∈ convexHull ℝ (normals K X) :=
    subset_convexHull ℝ (normals K X) ha
  have hneg : f a < 0 := lt_trans (hlt a hamem) hc
  rw [hv a] at hneg
  exact (not_lt_of_ge hnonneg) hneg

end NearCube
