-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FrameFour
public import NearCube.Sixteenths

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)}

theorem sixteenth_loss : ∀ᶠ n : ℕ in atTop, ∀ K : Set (Euc n),
    ((absent K).card:ℝ) ≤ (2:ℝ)^((7205/10000:ℝ)*n) → smallLoss K ((n+15)/16) := by
  filter_upwards [sixteenth_growth, eventually_ge_atTop (2:ℕ)] with n hl hn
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

theorem count_sixteen (hn : 1 ≤ n) (hK : IsConvexBody K) (ho : K ⊆ unitCube n)
    (hs : smallLoss K ((n+15)/16)) :
    illuminationNumber K ≤ 2^n ∧ deficit K ≤ (absent K).card ∧
    (absent K).card ≤ 2 * maxSeparated 2 (absent K) ∧
    2 * maxSeparated 2 (absent K) ≤ 32 * deficit K := by
  obtain ⟨A,hA,hsep,hcard,hdegree⟩ := sixteen_colors (absent K)
  have hsave := frame_service hn hK ho hs hA hsep (fun w _ => hdegree w)
  have hl := vertices_lower hn hK ho
  have hi := (independence_bounds hn (absent K)).1
  unfold deficit
  omega

theorem frame_sixteen : ∀ᶠ n : ℕ in atTop, ∀ K : Set (Euc n), IsConvexBody K →
    K ⊆ unitCube n → ((absent K).card:ℝ) ≤ (2:ℝ)^((7205/10000:ℝ)*n) →
    illuminationNumber K ≤ 2^n ∧ deficit K ≤ (absent K).card ∧
    (absent K).card ≤ 2 * maxSeparated 2 (absent K) ∧
    2 * maxSeparated 2 (absent K) ≤ 32 * deficit K := by
  filter_upwards [sixteenth_loss, eventually_ge_atTop (1:ℕ)] with n hs hn
  exact fun K hK ho ha => count_sixteen hn hK ho (hs K ha)

end NearCube
