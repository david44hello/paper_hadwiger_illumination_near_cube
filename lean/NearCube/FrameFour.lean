-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PatchData
public import NearCube.Service
public import NearCube.QuarterGrowth
public import NearCube.LossToCount
public import NearCube.LayerMarkov
public import NearCube.LossFew
public import NearCube.ManyColors
public import NearCube.ParityHalf
public import NearCube.FrameColor
public import NearCube.FrameLower
public import NearCube.SubexAlgebra

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)}

theorem quarter_loss : ∀ᶠ n : ℕ in atTop, ∀ K : Set (Euc n),
    ((absent K).card:ℝ) ≤ (2:ℝ)^((606/1000:ℝ)*n) → smallLoss K ((n+3)/4) := by
  filter_upwards [quarter_growth, eventually_ge_atTop (2:ℕ)] with n hl hn
  intro K ha x _ u _ hux hpos J hJ
  by_contra! hs
  let d := Jᶜ.card
  have hd : d = n-J.card := by simp [d, Finset.card_compl]
  have hjn : J.card ≤ n := by simpa using Finset.card_le_univ J
  have hd' := hl d (by omega) (by omega)
  have hc := layer_markov Jᶜ (r := (d-1)/4) (show 4*((d-1)/4) < d by omega)
    (fun i => |u i|) (fun i => abs_nonneg _) hpos hs
  have hcount : Nat.choose d ((d-1)/4) ≤ d * (absent K).card :=
    hc.trans (Nat.mul_le_mul_left _ (absence_count hux _ _))
  exact hd'.not_ge (calc
    (Nat.choose d ((d-1)/4) : ℝ) ≤ d * ((absent K).card:ℝ) := by exact_mod_cast hcount
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity))

theorem count_four (hn : 1 ≤ n) (hK : IsConvexBody K) (ho : K ⊆ unitCube n)
    (hs : smallLoss K ((n+3)/4)) :
    illuminationNumber K ≤ 2^n ∧ deficit K ≤ (absent K).card ∧
    (absent K).card ≤ 2 * maxSeparated 2 (absent K) ∧
    2 * maxSeparated 2 (absent K) ≤ 8 * deficit K := by
  obtain ⟨A,hA,hsep,hcard,hdegree⟩ := four_colors (absent K)
  have hsave := frame_service hn hK ho hs hA hsep (fun w _ => hdegree w)
  have hl := vertices_lower hn hK ho
  have hi := (independence_bounds hn (absent K)).1
  unfold deficit
  omega

theorem frame_four : ∀ᶠ n : ℕ in atTop, ∀ K : Set (Euc n), IsConvexBody K →
    K ⊆ unitCube n → ((absent K).card:ℝ) ≤ (2:ℝ)^((606/1000:ℝ)*n) →
    illuminationNumber K ≤ 2^n ∧ deficit K ≤ (absent K).card ∧
    (absent K).card ≤ 2 * maxSeparated 2 (absent K) ∧
    2 * maxSeparated 2 (absent K) ≤ 8 * deficit K := by
  filter_upwards [quarter_loss, eventually_ge_atTop (1:ℕ)] with n hs hn
  exact fun K hK ho ha => count_four hn hK ho (hs K ha)

/-- A uniform explicit error for the subexponential estimate in the unit cube. -/
theorem subexponential : ∀ᶠ n : ℕ in atTop, ∀ K : Set (Euc n), IsConvexBody K →
    K ⊆ unitCube n → ((absent K).card:ℝ) ≤ (2:ℝ)^((606/1000:ℝ)*n) →
    (absent K).card ≤ 2 * maxSeparated 2 (absent K) ∧
    (2:ℝ)*maxSeparated 2 (absent K) ≤
      (2 + 500 * Real.log ((deficit K:ℝ)+1) / n) * deficit K := by
  filter_upwards [frame_four, eventually_ge_atTop (1:ℕ)] with n h hn
  intro K hK ho ha
  obtain ⟨_,_,hl,hu⟩ := h K hK ho ha
  refine ⟨hl,?_⟩
  by_cases hk : deficit K = 0
  · have hz : maxSeparated 2 (absent K) = 0 := by omega
    simp [hz,hk]
  apply subexp_algebra hn (Nat.pos_of_ne_zero hk) hl hu
  intro r t hr ht
  have hsize : 4*r+1 ≤ n :=
    le_trans (Nat.le_mul_of_pos_left _ (show 0 < 2^t by positivity)) ht
  obtain ⟨A,hA,hsep,hcard,hdegree⟩ := many_colors (absent K) ht
  have hsave := frame_service hn hK ho (loss_few hsize hr) hA hsep
    (fun w _ => by have := hdegree w; omega)
  exact hcard.trans (Nat.mul_le_mul_left _ (show A.card ≤ deficit K by unfold deficit; omega))

end NearCube
