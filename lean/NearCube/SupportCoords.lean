-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Translation

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private lemma support_vertex_sign (w : Word n) (l : Fin n) :
    signedVertex w l = 1 ∨ signedVertex w l = -1 := by
  change (if w l then (1 : ℝ) else -1) = 1 ∨
    (if w l then (1 : ℝ) else -1) = -1
  cases w l <;> simp

theorem support_linear_coordinates (f : Euc n →ₗ[ℝ] ℝ) :
    ∃ a : Coords n, ∀ y : Euc n, f y = ∑ l, y l * a l := by
  let e : Fin n → Euc n := fun i =>
    WithLp.toLp 2 (fun j => if i = j then (1 : ℝ) else 0)
  have hexp (y : Euc n) : (∑ i, y i • e i) = y := by
    ext j
    let ev : Euc n →+ ℝ :=
      { toFun := fun v => v j
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change ev (∑ i, y i • e i) = y j
    rw [map_sum, Finset.sum_eq_single j]
    · change y j * (if j = j then (1 : ℝ) else 0) = y j
      simp
    · intro i _ hij
      change y i * (if i = j then (1 : ℝ) else 0) = 0
      simp [hij]
    · simp
  refine ⟨fun i => f (e i), ?_⟩
  intro y
  calc
    f y = f (∑ i, y i • e i) := congrArg f (hexp y).symm
    _ = ∑ i, y i * f (e i) := by
      simp only [map_sum, map_smul, smul_eq_mul]

theorem missed_functional (hK : IsConvexBody K) (hx : x ∈ frontier K)
    {m : Coords n} (hm : inward w m ≠ 0)
    (h : ¬ Illuminates K (inward w m) x) :
    ∃ u : Coords n, u ≠ 0 ∧ (∀ y ∈ K, ∑ l, (depth w x l - depth w y l)*u l ≤ 0) ∧
      ∑ l, m l * u l ≤ 0 := by
  rw [illuminates_iff_forall_outwardNormal_neg hK hx hm] at h
  obtain ⟨f, hbad⟩ := not_forall.mp h
  obtain ⟨hf, hneg⟩ := not_imp.mp hbad
  obtain ⟨a, ha⟩ := support_linear_coordinates f
  let u : Coords n := fun l => signedVertex w l * a l
  have hrep (y : Euc n) : f y = ∑ l, reflectAt w y l * u l := by
    rw [ha y]
    refine Finset.sum_congr rfl ?_
    intro l _
    change y l * a l =
      (signedVertex w l * y l) * (signedVertex w l * a l)
    rcases support_vertex_sign w l with hs | hs <;> rw [hs] <;> ring
  refine ⟨u, ?_, ?_, ?_⟩
  · intro hu
    apply hf.2.1
    apply LinearMap.ext
    intro y
    rw [hrep y, hu]
    simp
  · intro y hy
    calc
      ∑ l, (depth w x l - depth w y l) * u l = f y - f x := by
        rw [hrep y, hrep x, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro l _
        unfold depth
        ring
      _ ≤ 0 := sub_nonpos.mpr (hf.2.2 y hy)
  · have he : f (inward w m) = -(∑ l, m l * u l) := by
      rw [ha (inward w m), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro l _
      change (-(signedVertex w l * m l)) * a l =
        -(m l * (signedVertex w l * a l))
      ring
    rw [he] at hneg
    exact neg_nonneg.mp (le_of_not_gt hneg)

theorem support_box (hin : box z r ⊆ K) (hr : 0 ≤ r)
    {u : Coords n} (hu : ∀ y ∈ K, ∑ l, (depth w x l - depth w y l)*u l ≤ 0) :
    r * (∑ l, |u l|) ≤ ∑ l, (depth w z l - depth w x l)*u l := by
  let t : Coords n := fun l => if 0 ≤ u l then r else -r
  let y : Euc n := WithLp.toLp 2 (fun l => z l + signedVertex w l * t l)
  have hy (l : Fin n) : y l = z l + signedVertex w l * t l := rfl
  have hbox : y ∈ box z r := by
    intro l
    have hs : |signedVertex w l| = 1 := by
      rcases support_vertex_sign w l with h | h <;> simp [h]
    rw [hy l, add_sub_cancel_left, abs_mul, hs, one_mul]
    change |(if 0 ≤ u l then r else -r)| ≤ r
    split <;> simp [abs_of_nonneg hr]
  have hd (l : Fin n) : depth w y l = depth w z l - t l := by
    unfold depth reflectAt
    rw [hy l]
    rcases support_vertex_sign w l with hs | hs <;> rw [hs] <;> ring
  have ht (l : Fin n) : t l * u l = r * |u l| := by
    change (if 0 ≤ u l then r else -r) * u l = r * |u l|
    by_cases hl : 0 ≤ u l
    · rw [if_pos hl, abs_of_nonneg hl]
    · rw [if_neg hl, abs_of_neg (lt_of_not_ge hl)]
      ring
  apply sub_nonpos.mp
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    ∑ l, (r * |u l| - (depth w z l - depth w x l) * u l) =
        ∑ l, (depth w x l - depth w y l) * u l := by
      refine Finset.sum_congr rfl ?_
      intro l _
      rw [hd l, ← ht l]
      ring
    _ ≤ 0 := hu y (hin hbox)

end NearCube
