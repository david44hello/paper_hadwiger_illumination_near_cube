-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.NearBit
public import NearCube.NearLaw

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F G : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y : Fin m → Mesh N} {w u : Word m} {S : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {P : Word m → ℝ} {c : Bool} {r t T ε η β : ℝ}

def correctionCost (S : Finset (Word m)) (H : Finset (Fin m)) (T : ℝ) (w : Word m) :=
  T + (2 + ∑ i ∈ H, badPair S w i)/H.card

theorem near_average (hf : Convex ℝ F) (h0 : (0:Euc m) ∈ F) (ht : 0 < T)
    (hh : H.Nonempty) (c : Bool) (w : Word m) :
    ∃ x ∈ F, ∀ j, |x j - signedVertex w j| ≤
      correctionCost (byParity (farWords F T) c) H T w := by
  let S := byParity (farWords F T) c
  have hp : 0 < (H.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hh
  let a := fun _ : Fin m => (H.card:ℝ)⁻¹
  have h1 : ∑ i ∈ H, a i = 1 := by simp [a,nsmul_eq_mul,hp.ne']
  choose x hx hx' using corner_approx h0 ht c w
  refine ⟨∑ i ∈ H, a i • x i,hf.sum_mem (fun _ _ => inv_nonneg.mpr hp.le)
    h1 (fun i _ => hx i),?_⟩
  intro j
  have hs : (∑ i ∈ H, if i = j then (2:ℝ) else 0) ≤ 2 := by
    rw [Finset.sum_ite_eq'];split <;> norm_num
  rw [coord_sum,show (∑ i ∈ H, a i * x i j) - signedVertex w j =
    ∑ i ∈ H, a i * (x i j - signedVertex w j) by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,h1,one_mul]]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ H, a i * (T + badPair S w i + (if i = j then 2 else 0)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hn : 0 ≤ a i := inv_nonneg.mpr hp.le
      rw [abs_mul,abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left (hx' i j) hn
    _ ≤ _ := by
      unfold a
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
        nsmul_eq_mul,← div_eq_inv_mul,correctionCost,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
      unfold S
      linarith

end NearCube
