-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private lemma limiting_continuous_inward (w : Word n) :
    Continuous (inward w) := by
  let L : Coords n →ₗ[ℝ] Euc n :=
    { toFun := WithLp.toLp 2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hc : Continuous (fun m : Coords n => fun l : Fin n =>
      -(signedVertex w l * m l)) := by
    apply continuous_pi
    intro l
    exact (continuous_const.mul (continuous_apply l)).neg
  exact L.continuous_of_finiteDimensional.comp hc

private lemma limiting_tendsto_perturbed (w : Word n) (z : Euc n)
    (r : ℝ) (i j : Fin n) (A : ℝ) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun k => perturbed w z r i j A (e k)) atTop
      (𝓝 (perturbed w z r i j A 0)) := by
  apply tendsto_pi_nhds.mpr
  intro l
  have hc (a : ℝ) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) :=
    tendsto_const_nhds
  by_cases hlj : l = j
  · simp only [perturbed, if_pos hlj]
    exact (((hc (2-r-depth w z l)).div ((hc 1).sub he)
      (by norm_num)).add (he.pow 2)).neg
  · simp only [perturbed, if_neg hlj]
    by_cases hli : l = i
    · simp only [if_pos hli, trim, div_eq_mul_inv]
      exact (hc (depth w z l)).sub
        (((hc 1).sub (he.mul (hc ((2*(1-r))⁻¹)))).mul (hc A))
    · simp only [if_neg hli]
      exact hc (depth w z l - 0)

private lemma limiting_missesAt {e : ℕ → ℝ} {u : ℕ → Euc n}
    (he : Tendsto e atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 x))
    (hm : ∀ k, missesAt K w z r i A (e k) (u k)) :
    missesAt K w z r i A 0 x := by
  intro j hji
  have hd : Tendsto
      (fun k => inward w (perturbed w z r i j A (e k))) atTop
      (𝓝 (inward w (perturbed w z r i j A 0))) :=
    ((limiting_continuous_inward w).tendsto _).comp
      (limiting_tendsto_perturbed w z r i j A he)
  exact (isOpen_illuminates_prod K).isClosed_compl.mem_of_tendsto
    (hd.prodMk_nhds hu) (Eventually.of_forall fun k => hm k j hji)

private lemma limiting_closed_cell (w : Word n) (z : Euc n)
    (r : ℝ) (i : Fin n) :
    IsClosed {p : ℝ × Euc n | endpointCell w z r i p.1 p.2} := by
  have hd (l : Fin n) :
      Continuous (fun p : ℝ × Euc n => depth w p.2 l) := by
    let L : Euc n →ₗ[ℝ] ℝ :=
      { toFun := fun a => a l
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have hp : Continuous (fun p : ℝ × Euc n => p.2 l) :=
      L.continuous_of_finiteDimensional.comp continuous_snd
    unfold depth reflectAt
    exact continuous_const.sub (continuous_const.mul hp)
  have hb : Continuous (fun p : ℝ × Euc n => r + 2 * p.1 ^ 2) := by
    fun_prop
  let D (l : Fin n) :=
    {p : ℝ × Euc n | depth w p.2 l ≤ r + 2 * p.1 ^ 2}
  have hD (l : Fin n) : IsClosed (D l) :=
    isClosed_le (hd l) hb
  have hi : IsClosed {p : ℝ × Euc n |
      depth w p.2 i ≤ r + (1-r) * depth w z i} :=
    isClosed_le (hd i) continuous_const
  have heq : {p : ℝ × Euc n | endpointCell w z r i p.1 p.2} =
      {p : ℝ × Euc n | depth w p.2 i ≤ r + (1-r) * depth w z i} ∩
        (⋂ l : Fin n, ⋂ (_ : l ≠ i), D l) := by
    apply Set.ext
    intro p
    simp only [mem_setOf_eq, endpointCell, mem_inter_iff, mem_iInter, D]
  rw [heq]
  exact hi.inter (isClosed_iInter fun l => isClosed_iInter fun _ => hD l)

private lemma limiting_small_sequence (hr : 2/3 ≤ r) (hr' : r < 1) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ k, smallPerturb r (e k) := by
  let δ : ℝ := min ((1-r)/2) (1/200)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ₁ : δ ≤ (1-r)/2 := min_le_left _ _
  have hδ₂ : δ ≤ 1/200 := min_le_right _ _
  let e : ℕ → ℝ := fun k => min δ (1 / ((k : ℝ) + 1))
  have he : Tendsto e atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => δ) atTop (𝓝 δ) :=
      tendsto_const_nhds
    have ht := hc.min tendsto_one_div_add_atTop_nhds_zero_nat
    rw [min_eq_right hδ.le] at ht
    exact ht
  refine ⟨e, he, ?_⟩
  intro k
  have hle : e k ≤ δ := min_le_left _ _
  refine ⟨hr, hr', ?_, by linarith, by linarith⟩
  exact lt_min hδ (by positivity)

theorem limiting_either (hr : 2/3 ≤ r) (hr' : r < 1) (hK : IsConvexBody K)
    (v : Euc n)
    (h : ∀ ε : ℝ, smallPerturb r ε →
      ∃ x ∈ frontier K, ¬ Illuminates K v x ∧
        (endpointCell w z r i ε x ∨ endpointCell (flipAt w i) z r i ε x) ∧
        missesAt K w z r i A ε x ∧ missesAt K (flipAt w i) z r i (2*(1-r)-A) ε x) :
    ∃ x ∈ edgeLimits K w z r i A, ¬ Illuminates K v x := by
  obtain ⟨e, he, hs⟩ := limiting_small_sequence hr hr'
  choose u hu using fun k => h (e k) (hs k)
  have hfront : IsCompact (frontier K) :=
    hK.isCompact.of_isClosed_subset isClosed_frontier hK.frontier_subset
  obtain ⟨x, hx, φ, hφ, hlim⟩ :=
    hfront.tendsto_subseq (fun k => (hu k).1)
  have heφ : Tendsto (e ∘ φ) atTop (𝓝 0) :=
    he.comp hφ.tendsto_atTop
  have hcell :
      endpointCell w z r i 0 x ∨ endpointCell (flipAt w i) z r i 0 x := by
    have hc := (limiting_closed_cell w z r i).union
      (limiting_closed_cell (flipAt w i) z r i)
    exact hc.mem_of_tendsto (heφ.prodMk_nhds hlim)
      (Eventually.of_forall fun k => (hu (φ k)).2.2.1)
  have hm₁ : missesAt K w z r i A 0 x :=
    limiting_missesAt heφ hlim (fun k => (hu (φ k)).2.2.2.1)
  have hm₂ : missesAt K (flipAt w i) z r i (2*(1-r)-A) 0 x :=
    limiting_missesAt heφ hlim (fun k => (hu (φ k)).2.2.2.2)
  have hv : ¬ Illuminates K v x :=
    (isOpen_illuminated_points K v).isClosed_compl.mem_of_tendsto hlim
      (Eventually.of_forall fun k => (hu (φ k)).2.1)
  refine ⟨x, ?_, hv⟩
  unfold edgeLimits
  rw [Set.mem_union]
  rcases hcell with hc | hc
  · exact Or.inl ⟨hx, hc, hm₁, hm₂⟩
  · refine Or.inr ⟨hx, hc, hm₂, ?_⟩
    rw [flip_twice, sub_sub_cancel]
    exact hm₁

end NearCube
