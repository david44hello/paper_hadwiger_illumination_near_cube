-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SavingPlan
public import NearCube.SavingAbove

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {x y z : Euc m} {δ η : ℝ} {u : Fin m → ℝ}

variable {t ε γ ρ : ℝ} {F Z : Set (Euc m)}

theorem saves_reserved (hk : 1 ≤ k) (hm : 2*k < m) (hs : 1 ≤ s)
    (hd : separated 5 D) (hp : reservedPlan k s D) : saves k D := by
  intro Z hc hmiss
  obtain ⟨ρ,hρ,hρ',hsep⟩ := savings_gap hc hmiss
  obtain ⟨f,ε,γ,hε,hε',hγ,hf,hg⟩ := hp
  obtain ⟨η,he,he',heq⟩ := choose_margin m hγ
  let δ := η*ρ
  have hδ : 0 < δ := mul_pos he hρ
  have hδ' : δ ≤ 1/2 := by unfold δ; nlinarith
  let d := fun w => if w ∈ neighborsOf D then light w (flipsInto w D) δ else light w (f w) ε
  have hm' : 1 ≤ m := by omega
  refine ⟨d,fun w _ => ?_,?_⟩
  · unfold d
    split
    · exact light_ne hm' hδ w _
    exact light_ne hm' hε w _
  intro F hF z hz H t x y hH ht ht' hx hy hz' hbin b hb huse
  rcases hg y hy H hH hbin with h|⟨v,hv,r,hr,hv'⟩
  case inr =>
    have hn : v ∉ D ∧ v ∉ neighborsOf D := by simpa only [Finset.mem_union,not_or] using hv
    refine ⟨v,hn.1,?_⟩
    rw [show d v = light v (f v) ε by simp only [d,if_neg hn.2]]
    exact short_reaches hk hm hF ht ht' hx hz' hr (light_ne hm' hε v _) hv'
  by_cases hv : b ∈ D
  case neg =>
    refine ⟨b,hv,?_⟩
    have hlt (A : Finset (Fin m)) (ha : A.card ≤ s) (u : ℝ) (hu : 0 < u) :
        (k:ℝ) < freeDepth y A + A.card*(u/4) :=
      (lt_of_lt_of_le (lt_add_of_pos_right _ hγ) (h A ha)).trans_le
        (le_add_of_nonneg_right (by positivity))
    unfold d
    split
    · exact lit_retained hk hm hF hz ht ht' hx hy hz' hb hδ hδ'
        (hlt _ ((reserved_small hd b).trans hs) _ hδ)
    exact lit_retained hk hm hF hz ht ht' hx hy hz' hb hε hε' (hlt _ (hf b) _ hε)
  obtain ⟨i,hi⟩ := hsep z (huse.resolve_left (not_not.mpr hv)) b hv
  have hi' : separated 2 D := fun v hv w hw hn => le_trans (by decide : 2 ≤ 5) (hd v hv w hw hn)
  refine ⟨flipAt b i,independent_flip hi' hv i,?_⟩
  simp only [d,if_pos (neighbors_mem hv i)]
  exact lit_neighbor hk hm hF hz ht ht' hx hy hz' hb he he' hδ hδ'
    (mul_le_mul_of_nonneg_left hi he.le) hv
    ((add_lt_add_right heq _).trans_le (h _ ((reserved_small hd _).trans hs)))

theorem saves_finite (hk : 1 ≤ k) (hc : shorteningCondition m k s) (hd : separated 5 D) :
    saves k D := by
  rcases le_or_gt m (3*k) with h|h
  · exact saves_reserved hk (by have := hc.1; omega) (short_nonzero hk h hc) hd
      (reserved_finite hk hc hd)
  exact saves_above hk h (few_of_three h fun v hv w hw hn =>
    le_trans (by decide : 3 ≤ 5) (hd v hv w hw hn))

end NearCube
