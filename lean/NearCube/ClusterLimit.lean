-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x z : Euc n} {i j : Fin n}

private lemma smallPerturb_sequence (hr : 2/3 ≤ r) (hr' : r < 1) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ k, smallPerturb r (e k) := by
  let b : ℝ := min (1-r) (1/100)
  have hb : 0 < b := by
    exact lt_min (sub_pos.mpr hr') (by norm_num)
  let e : ℕ → ℝ := fun k => (b / 2) * (1 / 2 : ℝ) ^ k
  have hp : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨e, ?_, ?_⟩
  · simpa only [e, mul_zero] using hp.const_mul (b / 2)
  · intro k
    have hpos : 0 < e k :=
      mul_pos (half_pos hb) (pow_pos (by norm_num) k)
    have hpow : (1 / 2 : ℝ) ^ k ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hlt : e k < b := by
      calc
        e k ≤ b / 2 * 1 :=
          mul_le_mul_of_nonneg_left hpow (half_pos hb).le
        _ < b := by linarith
    exact ⟨hr, hr', hpos, hlt.trans_le (min_le_left _ _),
      hlt.trans_le (min_le_right _ _)⟩

private lemma continuous_depth_coord (w : Word n) (l : Fin n) :
    Continuous (fun y : Euc n => depth w y l) := by
  let L : Euc n →ₗ[ℝ] ℝ :=
    { toFun := fun y => y l
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  change Continuous (fun y : Euc n => (1 : ℝ) - signedVertex w l * L y)
  exact continuous_const.sub (continuous_const.mul L.continuous_of_finiteDimensional)

private lemma continuousAt_perturbed_coord (w : Word n) (z : Euc n)
    (r : ℝ) (i j : Fin n) (A : ℝ) (l : Fin n) :
    ContinuousAt (fun t : ℝ => perturbed w z r i j A t l) 0 := by
  by_cases hlj : l = j
  · simp only [perturbed, if_pos hlj]
    fun_prop (disch := norm_num)
  · by_cases hli : l = i
    · simp only [perturbed, if_neg hlj, if_pos hli, trim, div_eq_mul_inv]
      fun_prop
    · simp only [perturbed, if_neg hlj, if_neg hli]
      exact continuousAt_const

lemma continuousAt_inward_perturbed (w : Word n) (z : Euc n)
    (r : ℝ) (i j : Fin n) (A : ℝ) :
    ContinuousAt (fun t : ℝ => inward w (perturbed w z r i j A t)) 0 := by
  let L : Coords n →ₗ[ℝ] Euc n :=
    { toFun := WithLp.toLp 2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let f : ℝ → Coords n :=
    fun t l => -(signedVertex w l * perturbed w z r i j A t l)
  have hf : Tendsto f (𝓝 0) (𝓝 (f 0)) := by
    apply tendsto_pi_nhds.mpr
    intro l
    change ContinuousAt
      (fun t : ℝ => -(signedVertex w l * perturbed w z r i j A t l)) 0
    exact (continuousAt_const.mul
      (continuousAt_perturbed_coord w z r i j A l)).neg
  change Tendsto (L ∘ f) (𝓝 0) (𝓝 (L (f 0)))
  exact (L.continuous_of_finiteDimensional.tendsto (f 0)).comp hf

private lemma miss_of_tendsto {U X : ℕ → Euc n} {u : Euc n}
    (hu : Tendsto U atTop (𝓝 u)) (hx : Tendsto X atTop (𝓝 x))
    (hm : ∀ k, ¬ Illuminates K (U k) (X k)) :
    ¬ Illuminates K u x := by
  have hpair : Tendsto (fun k => (U k, X k)) atTop (𝓝 (u, x)) :=
    hu.prodMk_nhds hx
  intro h
  have hmem : {p : Euc n × Euc n | Illuminates K p.1 p.2} ∈ 𝓝 (u, x) :=
    (isOpen_illuminates_prod K).mem_nhds h
  have hev : ∀ᶠ k in atTop, Illuminates K (U k) (X k) :=
    hpair hmem
  obtain ⟨k, hk⟩ := hev.exists
  exact hm k hk

private lemma endpointCell_limit {e : ℕ → ℝ} {X : ℕ → Euc n}
    (he : Tendsto e atTop (𝓝 0)) (hx : Tendsto X atTop (𝓝 x))
    (h : ∀ k, endpointCell w z r i (e k) (X k)) :
    endpointCell w z r i 0 x := by
  have hd (l : Fin n) :
      Tendsto (fun k => depth w (X k) l) atTop (𝓝 (depth w x l)) :=
    ((continuous_depth_coord w l).tendsto x).comp hx
  constructor
  · have hb : Tendsto (fun _ : ℕ => r + (1-r) * depth w z i) atTop
        (𝓝 (r + (1-r) * depth w z i)) := tendsto_const_nhds
    exact le_of_tendsto_of_tendsto (hd i) hb
      (Eventually.of_forall fun k => (h k).1)
  · intro l hl
    have hb : Tendsto (fun k => r + 2 * (e k)^2) atTop
        (𝓝 (r + 2 * (0 : ℝ)^2)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (he.pow 2))
    exact le_of_tendsto_of_tendsto (hd l) hb
      (Eventually.of_forall fun k => (h k).2 l hl)

private lemma missesAt_limit {e : ℕ → ℝ} {X : ℕ → Euc n}
    (he : Tendsto e atTop (𝓝 0)) (hx : Tendsto X atTop (𝓝 x))
    (h : ∀ k, missesAt K w z r i A (e k) (X k)) :
    missesAt K w z r i A 0 x := by
  intro j hj
  have hu : Tendsto (fun k => inward w (perturbed w z r i j A (e k)))
      atTop (𝓝 (inward w (perturbed w z r i j A 0))) :=
    (continuousAt_inward_perturbed w z r i j A).tendsto.comp he
  exact miss_of_tendsto hu hx (fun k => h k j hj)

theorem cluster_sequence {v : ℝ → Euc n} (hv : ContinuousAt v 0)
    (hr : 2/3 ≤ r) (hr' : r < 1) (hK : IsConvexBody K)
    (h : ∀ ε : ℝ, smallPerturb r ε →
      ∃ x ∈ frontier K, ¬ Illuminates K (v ε) x ∧ endpointCell w z r i ε x ∧
        missesAt K w z r i A ε x ∧ missesAt K (flipAt w i) z r i (2*(1-r)-A) ε x) :
    ∃ x ∈ cluster K w z r i A, ¬ Illuminates K (v 0) x := by
  obtain ⟨e, he, hsmall⟩ := smallPerturb_sequence hr hr'
  choose X hX using fun k : ℕ => h (e k) (hsmall k)
  have hfront : IsCompact (frontier K) :=
    hK.isCompact.of_isClosed_subset isClosed_frontier hK.frontier_subset
  have hmem : ∀ k, X k ∈ frontier K := fun k => (hX k).1
  obtain ⟨y, hy, φ, hφ, hlim⟩ := hfront.tendsto_subseq hmem
  have heφ : Tendsto (e ∘ φ) atTop (𝓝 0) :=
    he.comp hφ.tendsto_atTop
  refine ⟨y, ⟨hy, ?_, ?_, ?_⟩, ?_⟩
  · exact endpointCell_limit heφ hlim (fun k => (hX (φ k)).2.2.1)
  · exact missesAt_limit heφ hlim (fun k => (hX (φ k)).2.2.2.1)
  · exact missesAt_limit heφ hlim (fun k => (hX (φ k)).2.2.2.2)
  · exact miss_of_tendsto (hv.tendsto.comp heφ) hlim
      (fun k => (hX (φ k)).2.1)

end NearCube
