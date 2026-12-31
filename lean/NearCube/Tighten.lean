-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Frames

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

private lemma coordinate_interval {n : ℕ} {K : Set (Euc n)} {z : Euc n} {r : ℝ}
    (hr : 0 < r) (hK : IsConvexBody K) (hin : box z r ⊆ K) (hout : K ⊆ Q n)
    (i : Fin n) :
    ∃ c d : ℝ, 0 < d ∧ d ≤ 1 ∧
      (∀ x ∈ K, c - d ≤ x i ∧ x i ≤ c + d) ∧
      (∃ x ∈ K, x i = c + d) ∧ (∃ x ∈ K, x i = c - d) := by
  let f : Euc n →ₗ[ℝ] ℝ :=
    { toFun := fun x => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hc : Continuous (fun x : Euc n => x i) :=
    f.continuous_of_finiteDimensional
  obtain ⟨a, ha, hmin⟩ :=
    hK.isCompact.exists_isMinOn hK.nonempty hc.continuousOn
  obtain ⟨b, hb, hmax⟩ :=
    hK.isCompact.exists_isMaxOn hK.nonempty hc.continuousOn
  let lo : Euc n := WithLp.toLp 2 (fun j => z j - r)
  let hi : Euc n := WithLp.toLp 2 (fun j => z j + r)
  have hlo : lo ∈ K := by
    apply hin
    intro j
    change |z j - r - z j| ≤ r
    rw [show z j - r - z j = -r by ring, abs_neg, abs_of_pos hr]
  have hhi : hi ∈ K := by
    apply hin
    intro j
    change |z j + r - z j| ≤ r
    rw [show z j + r - z j = r by ring, abs_of_pos hr]
  have hlow : a i ≤ z i - r := hmin hlo
  have hhigh : z i + r ≤ b i := hmax hhi
  have haQ : |a i - (0 : ℝ)| ≤ 1 := hout ha i
  have hbQ : |b i - (0 : ℝ)| ≤ 1 := hout hb i
  refine ⟨(a i + b i) / 2, (b i - a i) / 2, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hr, hlow, hhigh]
  · linarith only [(abs_le.mp haQ).1, (abs_le.mp hbQ).2]
  · intro x hx
    have hax : a i ≤ x i := hmin hx
    have hxb : x i ≤ b i := hmax hx
    constructor
    · linarith only [hax]
    · linarith only [hxb]
  · exact ⟨b, hb, by ring⟩
  · exact ⟨a, ha, by ring⟩

private lemma coordinate_affine_equiv {n : ℕ} (c d : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) :
    ∃ G : Euc n ≃ᵃ[ℝ] Euc n, ∀ (x : Euc n) (i : Fin n),
      G x i = (x i - c i) / d i := by
  let L : Euc n ≃ₗ[ℝ] Euc n :=
    { toFun := fun x => WithLp.toLp 2 (fun i => x i / d i)
      invFun := fun x => WithLp.toLp 2 (fun i => x i * d i)
      map_add' := by
        intro x y
        ext i
        change (x i + y i) / d i = x i / d i + y i / d i
        exact add_div _ _ _
      map_smul' := by
        intro a x
        ext i
        change (a * x i) / d i = a * (x i / d i)
        ring
      left_inv := by
        intro x
        ext i
        change x i / d i * d i = x i
        exact div_mul_cancel₀ _ (hd i).ne'
      right_inv := by
        intro x
        ext i
        change x i * d i / d i = x i
        exact (div_eq_iff (hd i).ne').mpr rfl }
  let v : Euc n := WithLp.toLp 2 c
  let e : Euc n ≃ Euc n :=
    { toFun := fun x => L (x - v)
      invFun := fun y => L.symm y + v
      left_inv := by
        intro x
        simp
      right_inv := by
        intro y
        simp }
  have he (x : Euc n) : e x = L (x - v) := rfl
  let G : Euc n ≃ᵃ[ℝ] Euc n :=
    { toEquiv := e
      linear := L
      map_vadd' := by
        intro x y
        simp only [he, vadd_eq_add, add_sub_assoc, map_add] }
  refine ⟨G, ?_⟩
  intro x i
  rfl

private lemma coordinate_inverse_bound {a b c d : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) :
    |a - b| ≤ |(a - c) / d - (b - c) / d| := by
  have he : ((a - c) / d - (b - c) / d) * d = a - b := by
    rw [← sub_div, div_mul_cancel₀ _ hd.ne']
    ring
  calc
    |a - b| = |((a - c) / d - (b - c) / d) * d| := by rw [he]
    _ = |(a - c) / d - (b - c) / d| * d := by
      rw [abs_mul, abs_of_pos hd]
    _ ≤ |(a - c) / d - (b - c) / d| :=
      mul_le_of_le_one_right (abs_nonneg _) hd1

theorem tighten {n : ℕ} {K : Set (Euc n)} {z : Euc n} {r : ℝ} (hr : 0 < r)
    (hK : IsConvexBody K) (hin : box z r ⊆ K) (hout : K ⊆ Q n) :
    ∃ (G : Euc n ≃ᵃ[ℝ] Euc n) (z' : Euc n), placed (G '' K) z' r := by
  choose c d hs using coordinate_interval hr hK hin hout
  have hd : ∀ i, 0 < d i := fun i => (hs i).1
  obtain ⟨G, hG⟩ := coordinate_affine_equiv c d hd
  refine ⟨G, G z, hK.affine_image G, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := G.surjective y
    refine ⟨x, hin ?_, rfl⟩
    intro i
    have hdist : |G x i - G z i| ≤ r := hy i
    rw [hG, hG] at hdist
    exact (coordinate_inverse_bound (a := x i) (b := z i) (c := c i)
      (hd i) (hs i).2.1).trans hdist
  · rintro _ ⟨x, hx, rfl⟩
    intro i
    change |G x i - (0 : ℝ)| ≤ 1
    rw [sub_zero, hG, abs_le]
    have hxi := (hs i).2.2.1 x hx
    constructor
    · apply (le_div_iff₀ (hd i)).mpr
      linarith only [hxi.1]
    · apply (div_le_iff₀ (hd i)).mpr
      linarith only [hxi.2]
  · intro i
    obtain ⟨x, hx, hxi⟩ := (hs i).2.2.2.1
    obtain ⟨y, hy, hyi⟩ := (hs i).2.2.2.2
    refine ⟨⟨G x, ⟨x, hx, rfl⟩, ?_⟩, ⟨G y, ⟨y, hy, rfl⟩, ?_⟩⟩
    · rw [hG, div_eq_iff (hd i).ne']
      linarith only [hxi]
    · rw [hG, div_eq_iff (hd i).ne']
      linarith only [hyi]

end NearCube
