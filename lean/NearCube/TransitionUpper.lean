-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ExceptionMain
public import NearCube.TransitionGrowth
public import NearCube.TransitionExamples

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

theorem transition_bound (h : IsConvexBody K) (ho : K ⊆ unitCube n)
    (hm : 1 ≤ m) (hn : 100*m^2 ≤ n) (hl : smallLoss K (n-m)) (hk : deficit K < n) :
    (absent K).card ≤ transitionMax n (deficit K) := by
  have hn' : 2*m+2 ≤ n := by nlinarith
  by_cases hh : (absent K).card ≤ 2 * deficit K
  · unfold transitionMax
    split <;> omega
  have hc := crowded_of_loss (by omega) h ho hl
  have hi := crowded_max hm hn hk hc (lt_of_not_ge hh)
  have hp := (independence_bounds (by omega : 1 ≤ n) (absent K)).1
  unfold transitionMax
  split
  · omega
  obtain ⟨B,c,hB⟩ := crowded_choice hn' hk hc (by omega)
  have he := hB.full.trans hi
  obtain ⟨j,hj⟩ := clear_coordinate hB hc hn' (by omega) he
  have hd := degree_peak (c := c) hc hB.sub hB.sep (by omega) (by have := hB.small; omega)
  have hcb : c ∉ B := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (B ∩ flipSet c).card by omega)
    obtain ⟨hv,hv'⟩ := Finset.mem_inter.mp hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv'
    exact fun h => independent_flip hB.sep h i hv
  have hsave := frame_exception (by omega) h ho hl hB.sub hB.sep hcb hj
    (by
      intro w _ hw
      rw [into_count]
      have := hB.small
      have := other_count B hw
      omega)
  unfold deficit at he
  omega

theorem transition_linear : ∀ᶠ n : ℕ in atTop, ∀ K : Set (Euc n),
    IsConvexBody K → K ⊆ unitCube n → (absent K).card ≤ 8*n → deficit K < n →
    (absent K).card ≤ transitionMax n (deficit K) := by
  filter_upwards [transition_growth] with n hg
  obtain ⟨r,hr,hn⟩ := hg
  exact fun K h ho ha => transition_bound h ho (by omega) hn
    (loss_few (by nlinarith) (ha.trans_lt hr))

theorem transition_cube_upper : ∀ᶠ n : ℕ in atTop, ∀ K : Set (Euc n),
    IsConvexBody K → K ⊆ unitCube n →
    ((absent K).card:ℝ) ≤ (2:ℝ)^((606/1000:ℝ)*n) → deficit K < n →
    (absent K).card ≤ transitionMax n (deficit K) := by
  filter_upwards [transition_linear,frame_four] with n ht hf
  intro K h ho ha hk
  obtain ⟨_,_,h1,h2⟩ := hf K h ho ha
  exact ht K h ho (by omega) hk

end NearCube
