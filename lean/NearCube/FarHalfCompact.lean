-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FarHalfFrame

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {K : Set (Euc n)} {G : Euc n ≃ᵃ[ℝ] Euc n}
  {z x y : Euc n} {μ : ℝ} {u : Coords n} {i j : Fin n}

theorem compact_two_hulls {S T : Set (Euc n)} (hs : Convex ℝ S) (ht : Convex ℝ T)
    (hs0 : S.Nonempty) (ht0 : T.Nonempty) (hs' : IsCompact S) (ht' : IsCompact T) :
    IsCompact (convexHull ℝ (S ∪ T)) := by
  let f : ℝ × Euc n × Euc n → Euc n := fun p => p.1 • p.2.1 + (1-p.1) • p.2.2
  have he : convexHull ℝ (S ∪ T) = f '' (Icc 0 1 ×ˢ S ×ˢ T) := by
    rw [hs.convexHull_union ht hs0 ht0]
    ext x
    rw [mem_convexJoin]
    constructor
    · rintro ⟨a,ha,b,hb,p,q,hp,hq,he,rfl⟩
      exact ⟨(p,a,b),⟨⟨hp,by linarith⟩,ha,hb⟩,by simp [f,show 1-p = q by linarith]⟩
    rintro ⟨⟨p,a,b⟩,⟨⟨hp,hp'⟩,ha,hb⟩,rfl⟩
    exact ⟨a,ha,b,hb,p,1-p,hp,sub_nonneg.mpr hp',by ring,rfl⟩
  rw [he]
  exact (isCompact_Icc.prod (hs'.prod ht')).image (by unfold f;fun_prop)

def oneNormBall (n : ℕ) (a : ℝ) : Set (Euc n) := {x | ∑ i, |x i| ≤ a}

theorem one_norm_convex (n : ℕ) (a : ℝ) : Convex ℝ (oneNormBall n a) := by
  intro x hx y hy p q hp hq he
  change ∑ i, |(p • x + q • y) i| ≤ a
  calc
    _ ≤ ∑ i, (p * |x i| + q * |y i|) := by
      refine Finset.sum_le_sum fun i _ => ?_
      change |p*x i + q*y i| ≤ _
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hq])
    _ ≤ p * a + q * a := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hx hp) (mul_le_mul_of_nonneg_left hy hq)
    _ = a := by rw [← add_mul,he,one_mul]

theorem one_norm_box (n : ℕ) (a : ℝ) :
    oneNormBall n a ⊆ box (0 : Euc n) a := by
  intro x hx i
  change |x i - 0| ≤ a
  rw [sub_zero]
  exact (Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)).trans hx

theorem one_norm_compact {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IsCompact (oneNormBall n a) :=
  (box_body ha _).isCompact.of_isClosed_subset
    (isClosed_le (by fun_prop : Continuous fun x : Euc n => ∑ i, |x i|) continuous_const)
    (one_norm_box n a)

end NearCube
