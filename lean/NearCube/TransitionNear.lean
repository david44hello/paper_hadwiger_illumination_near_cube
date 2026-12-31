-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TransitionExamples
public import NearCube.PatchData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

theorem cut_near (hn : 8 ≤ n) {r : Word n → Coords n} (hr : cutRadii S r) :
    centerNear (cutBody S r) := by
  let b : Euc n := WithLp.toLp 2 fun _ => (1:ℝ)
  let G : Euc n ≃ᵃ[ℝ] Euc n :=
    AffineEquiv.homothetyUnitsMulHom b (Units.mk0 (2:ℝ) (by norm_num))
  have he (x : Euc n) (i : Fin n) : G x i = 2 * (x i - 1) + 1 := by
    unfold G
    rw [AffineEquiv.coe_homothetyUnitsMulHom_apply,AffineMap.homothety_apply]
    rfl
  refine ⟨G,?_,?_⟩
  · intro y hy
    obtain ⟨x,rfl⟩ := G.surjective y
    rw [G.injective.mem_set_image]
    have ht : 1/Real.sqrt 2 ≤ 3/4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
    have hh (i) : 1/8 ≤ x i ∧ x i ≤ 7/8 := by
      have hi := hy i
      change |G x i - 0| ≤ _ at hi
      rw [he,sub_zero,abs_le] at hi
      constructor <;> linarith
    refine ⟨fun i => ⟨by linarith [(hh i).1],by linarith [(hh i).2]⟩,fun v hv => ?_⟩
    apply le_trans _ (cut_lower hr hv x)
    calc
      (1:ℝ) ≤ ∑ _ : Fin n, (1/8:ℝ) := by
        simp
        linarith [show (8:ℝ) ≤ n by exact_mod_cast hn]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        unfold edgeGap
        cases h : v i
        · simpa [cubeCorner,h] using (hh i).1.trans (le_abs_self (x i))
        simp only [cubeCorner,h,ite_true]
        exact le_trans (by linarith [(hh i).2] : 1/8 ≤ -(x i - 1)) (neg_le_abs _)
  rintro _ ⟨x,hx,rfl⟩ i
  change |G x i - 0| ≤ 1
  rw [he,abs_le]
  constructor <;> linarith [(hx.1 i).1,(hx.1 i).2]

end NearCube
