-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.NearAverage

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F G : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y : Fin m → Mesh N} {w u : Word m} {S : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {P : Word m → ℝ} {c : Bool} {r t T ε η β : ℝ}

theorem correction_mean (hN : 0 < N) (ht : 0 ≤ t) (hη : 0 < η)
    (hy : ∀ i ∈ H, ∀ p, η ≤ fairSide t (Y i) p) (hh : H.Nonempty)
    (hs : sideEvent t Y S ≤ β) (T : ℝ) :
    (∑ w, sideLaw t Y w * correctionCost S H T w) ≤
      T + 2/H.card + (β + β/η) := by
  have hp : 0 < (H.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hh
  have h1 : (∑ w, sideLaw t Y w * ∑ i ∈ H, badPair S w i) ≤ H.card * (β+β/η) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      Finset.sum_le_sum (fun i hi => side_bad_pair hN ht hη (hy i hi) hs)
  simp only [correctionCost,mul_add,← mul_div_assoc,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.sum_div,side_total hN ht,one_mul]
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith

theorem near_small_mass (hf : Convex ℝ F) (h0 : (0:Euc m) ∈ F) (hT : 0 < T)
    (hN : 0 < N) (ht : 0 ≤ t) (hη : 0 < η)
    (hy : ∀ i ∈ H, ∀ p, η ≤ fairSide t (Y i) p) (hh : H.Nonempty)
    (hs : sideEvent t Y (byParity (farWords F T) c) ≤ β)
    (hb : T + 2/H.card + (β + β/η) ≤ ε) : nearLaw F (sideLaw t Y) ε := by
  refine ⟨correctionCost (byParity (farWords F T) c) H T,?_,
    (correction_mean hN ht hη hy hh hs T).trans hb,near_average hf h0 hT hh c⟩
  intro w
  unfold correctionCost
  exact add_nonneg hT.le (div_nonneg (add_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => bad_nonneg _ _ _)) (by positivity))

end NearCube
