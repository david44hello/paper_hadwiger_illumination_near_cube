-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LocalLight

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {w v : Word n} {i j : Fin n} {x y p : Euc n}
  {r a A h δ γ η C q β B g : ℝ}

private lemma limit_miss {U X : ℕ → Euc n} {u : Euc n}
    (hu : Tendsto U atTop (𝓝 u)) (hx : Tendsto X atTop (𝓝 x))
    (hm : ∀ k, ¬ Illuminates K (U k) (X k)) :
    ¬ Illuminates K u x := by
  intro h
  have hmem : {p : Euc n × Euc n | Illuminates K p.1 p.2} ∈ 𝓝 (u, x) :=
    (isOpen_illuminates_prod K).mem_nhds h
  have hev : ∀ᶠ k in atTop, Illuminates K (U k) (X k) := (hu.prodMk_nhds hx) hmem
  obtain ⟨k,hk⟩ := hev.exists
  exact hm k hk

theorem first_limit (hK : IsConvexBody K) (hr : r = 1/Real.sqrt 2)
    (hf : ∀ h : ℝ, firstBox r h → ∃ x ∈ residualSet K w i 0 h 0 h,
      (orthant w x ∨ orthant (flipAt w i) x) ∧ ¬ Illuminates K (otherEndLight w i 0.228) x) :
    ∃ x ∈ frontier K, (orthant w x ∨ orthant (flipAt w i) x) ∧
      ¬ Illuminates K (otherEndLight w i 0.228) x ∧
      ∀ j, j ≠ i → blocksTest K w x i j 0 (2*r-1) ∧
        blocksTest K (flipAt w i) x i j 0 (2*r-1) := by
  let e := fun k : ℕ => (2*r-1) + (1/2 : ℝ)*(1/2 : ℝ)^k
  have h1 : r < 0.7072 := hr ▸ root_interval.2
  have hev (k : ℕ) : firstBox r (e k) := by
    have hpos : 0 < (1/2:ℝ)^k := by positivity
    have hle : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    unfold firstBox e
    constructor <;> linarith
  have he : Tendsto e atTop (𝓝 (2*r-1)) := by
    have hp : Tendsto (fun k : ℕ => (1/2:ℝ)^k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [e] using (hp.const_mul (1/2:ℝ)).const_add (2*r-1)
  choose X hX using fun k => hf (e k) (hev k)
  have hc : IsCompact (frontier K) :=
    hK.isCompact.of_isClosed_subset isClosed_frontier hK.frontier_subset
  obtain ⟨z,hz,φ,hφ,hlim⟩ := hc.tendsto_subseq (show ∀ k, X k ∈ frontier K from fun k => (hX k).1.1.1)
  have hclosed (v : Word n) : IsClosed {p : Euc n | orthant v p} := by
    simp only [orthant, Set.setOf_forall]
    apply isClosed_iInter
    intro l
    exact isClosed_le continuous_const
      (continuous_const.mul (EuclideanSpace.proj l : Euc n →L[ℝ] ℝ).continuous)
  have hnear := (hclosed w).union (hclosed (flipAt w i))
  refine ⟨z,hz,hnear.mem_of_tendsto hlim (Eventually.of_forall (fun k => (hX (φ k)).2.1)),
    limit_miss tendsto_const_nhds hlim (fun k => (hX (φ k)).2.2),?_⟩
  intro j hj
  have hm (u : Word n) : Tendsto (fun k => inward u (singleTest i j 0 (e (φ k)))) atTop
      (𝓝 (inward u (singleTest i j 0 (2*r-1)))) := by
    let L : Coords n →ₗ[ℝ] Euc n :=
      { toFun := WithLp.toLp 2
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    let f := fun s : ℝ => fun l => -(signedVertex u l * singleTest i j 0 s l)
    have hcont : Continuous f := by
      refine continuous_pi fun l => ?_
      dsimp only [f,singleTest]
      split_ifs <;> fun_prop
    exact ((L.continuous_of_finiteDimensional.comp hcont).tendsto _).comp
      (he.comp hφ.tendsto_atTop)
  exact ⟨limit_miss (hm w) hlim (fun k => ((hX (φ k)).1.2.1 j hj).1),
    limit_miss (hm (flipAt w i)) hlim (fun k => ((hX (φ k)).1.2.1 j hj).2)⟩

end NearCube
