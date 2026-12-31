-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.Examples

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

theorem factor_limit (hK : IsConvexBody K)
    {D : ℕ → ℝ} {t : ℝ} (ht : 1 ≤ t) (hd : Tendsto D atTop (𝓝 t))
    (A : ℕ → Euc n →L[ℝ] Euc n) (b c : ℕ → Euc n)
    {L : Euc n →L[ℝ] Euc n} {p q : Euc n}
    (hA : Tendsto A atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 p)) (hc : Tendsto c atTop (𝓝 q))
    (hi : ∀ j, box (c j) (D j)⁻¹ ⊆ (fun x => A j x + b j) '' K)
    (ho : ∀ j, (fun x => A j x + b j) '' K ⊆ Q n)
    (hpos : ∀ j, 1 ≤ D j) :
    box q t⁻¹ ⊆ (fun x => L x + p) '' K ∧ (fun x => L x + p) '' K ⊆ Q n := by
  have ht' : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hev : Continuous (fun z : (Euc n →L[ℝ] Euc n) × Euc n => z.1 z.2) := by
    fun_prop
  constructor
  · intro y hy
    let v : Euc n := t • (y - q)
    have hv (i : Fin n) : |v i| ≤ 1 := by
      change |t * (y i - q i)| ≤ 1
      rw [abs_mul, abs_of_pos ht']
      calc
        _ ≤ t * t⁻¹ := mul_le_mul_of_nonneg_left (hy i) ht'.le
        _ = 1 := mul_inv_cancel₀ ht'.ne'
    let u : ℕ → Euc n := fun j => c j + (D j)⁻¹ • v
    have hu (j : ℕ) : u j ∈ box (c j) (D j)⁻¹ := by
      intro i
      have hj : 0 < D j := lt_of_lt_of_le zero_lt_one (hpos j)
      change |c j i + (D j)⁻¹ * v i - c j i| ≤ (D j)⁻¹
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (inv_pos.mpr hj)]
      exact mul_le_of_le_one_right (inv_pos.mpr hj).le (hv i)
    have hlim : Tendsto u atTop (𝓝 y) := by
      have he : q + t⁻¹ • v = y := by
        dsimp [v]
        rw [smul_smul, inv_mul_cancel₀ ht'.ne', one_smul, add_comm, sub_add_cancel]
      have hu' : Tendsto u atTop (𝓝 (q + t⁻¹ • v)) :=
        hc.add ((hd.inv₀ ht'.ne').smul tendsto_const_nhds)
      rwa [he] at hu'
    have hpre (j : ℕ) : ∃ x ∈ K, A j x + b j = u j :=
      hi j (hu j)
    choose X hX hEq using hpre
    obtain ⟨x, hx, φ, hφ, hxφ⟩ := hK.isCompact.tendsto_subseq hX
    refine ⟨x, hx, ?_⟩
    have hmap : Tendsto (fun k => A (φ k) (X (φ k)) + b (φ k))
        atTop (𝓝 (L x + p)) :=
      ((hev.tendsto (L, x)).comp
        ((hA.comp hφ.tendsto_atTop).prodMk_nhds hxφ)).add
          (hb.comp hφ.tendsto_atTop)
    simp only [hEq] at hmap
    exact tendsto_nhds_unique hmap (hlim.comp hφ.tendsto_atTop)
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) :=
      tendsto_const_nhds
    have hlim : Tendsto (fun j => A j x + b j) atTop (𝓝 (L x + p)) :=
      ((hev.tendsto (L, x)).comp (hA.prodMk_nhds hx')).add hb
    exact (outer_body n).isClosed.mem_of_tendsto hlim
      (Eventually.of_forall fun j => ho j ⟨x, hx, rfl⟩)

end NearCube
