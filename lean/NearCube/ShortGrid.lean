-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ShortMass

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

abbrev ShortGrid (m : ℕ) := Word m × Finset (Fin m) × (Fin m → Fin (32*m+1))

def shortEta (m : ℕ) : ℝ := 1 / (64*m)

def gridWeights (w : Fin m → Fin (32*m+1)) (i : Fin m) : ℝ :=
  ((w i).val : ℝ) * shortEta m

def gridSet (m k s : ℕ) : Finset (ShortGrid m) :=
  Finset.univ.filter fun p => m-2*k-s ≤ p.2.1.card ∧ p.2.1.card ≤ k

theorem grid_bound (hm : 3 ≤ m) (k s : ℕ) :
    ((gridSet m k s).card:ℝ) < Real.exp (2*m*Real.log (128*m)) := by
  have h1 := Finset.card_le_univ (gridSet m k s)
  have h2 : Fintype.card (ShortGrid m) = (128*m+4)^m := by
    simp only [ShortGrid,Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_fin,Fintype.card_finset,← mul_pow]
    congr 1
    ring
  rw [h2] at h1
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have he : 2*(m:ℝ)*Real.log (128*m) = m * (↑(2:ℕ)*Real.log (128*m)) := by push_cast; ring
  rw [he,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by positivity)]
  have h3 : ((gridSet m k s).card:ℝ) ≤ (128*(m:ℝ)+4)^m := by exact_mod_cast h1
  exact h3.trans_lt (pow_lt_pow_left₀ (by nlinarith) (by positivity) (by omega))

theorem grid_assignment (hk : 1 ≤ k) (hc : shorteningCondition m k s) (hd : separated 5 D) :
    ∃ f : Word m → Finset (Fin m), (∀ v, (f v).card = s) ∧
      ∀ b : Word m, ∀ H : Finset (Fin m), m-2*k-s ≤ H.card → H.card ≤ k →
        ∀ w : Fin m → Fin (32*m+1), ∃ v, f v ∩ H ∈ balancedChoices H (H.card/2) (gridWeights w) ∧
          v ∈ freeWords (freeCube b (f v ∩ H)) D := by
  have hm : 3 ≤ m := by have := hc.1; omega
  have hs : s ≤ m := by have := hc.1; omega
  have hp : (shortLayer m s).Nonempty := Finset.card_pos.mp
    (by rw [short_layer_card]; exact Nat.choose_pos hs)
  let U := fun p : ShortGrid m => shortGood p.1 p.2.1 (gridWeights p.2.2) s D
  have hu (p) (_ : p ∈ gridSet m k s) (v) : U p v ⊆ shortLayer m s := Finset.filter_subset _ _
  have hr (p) (h : p ∈ gridSet m k s) :
      2*(m:ℝ)*Real.log (128*m) * (shortLayer m s).card ≤ ∑ v, ((U p v).card:ℝ) := by
    rcases p with ⟨b,H,w⟩
    obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp h
    have hw := hc.2 H.card h1 h2
    obtain ⟨ha,hh⟩ := short_min_size hm hs hw
    have hpos (i) : 0 ≤ gridWeights w i := by unfold gridWeights shortEta; positivity
    have he : (2:ℝ)^(H.card/2) * H.card.choose (H.card/2) * (m-H.card).choose (s-H.card/2) ≤
        4 * ∑ v, ((shortGood b H (gridWeights w) s D v).card:ℝ) :=
      by exact_mod_cast short_mass hd hpos ha hh b
    have hms : (0:ℝ) < m.choose s := by exact_mod_cast Nat.choose_pos hs
    simp only [shorteningWeight,if_pos ha,le_div_iff₀ hms] at hw
    rw [short_layer_card]
    dsimp only [U]
    linarith only [hw,he]
  obtain ⟨f,hf,hg⟩ := random_choice hp U hu hr (grid_bound hm k s)
  refine ⟨f,fun v => (Finset.mem_powersetCard.mp (hf v)).2,?_⟩
  intro b H h1 h2 w
  obtain ⟨v,hv⟩ := hg (b,H,w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1,h2⟩)
  exact ⟨v,(Finset.mem_filter.mp hv).2⟩

end NearCube
