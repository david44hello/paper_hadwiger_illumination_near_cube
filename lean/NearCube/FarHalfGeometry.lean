-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FarHalfFrame
public import NearCube.FarHalfSign

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r : ℕ} {K : Set (Euc n)} {G : Euc n ≃ᵃ[ℝ] Euc n}
  {z x y : Euc n} {μ : ℝ} {u : Coords n} {i j : Fin n}

theorem far_signed (w : Word n) (j : Fin n) : |signedVertex w j| = 1 := by
  cases h : w j <;> simp [signedVertex,h]

theorem forward_mass (h : halfBand K) (ho : G '' K ⊆ Q n) (i : Fin n) :
    ∑ j, |frameMatrix G i j| ≤ 2 := by
  let w := alignWord (frameMatrix G i)
  let v := (1/2:ℝ) • signedVertex w
  have hv : v ∈ box 0 (1/2) := by
    intro j
    change |1/2 * signedVertex w j - 0| ≤ 1/2
    rw [sub_zero,abs_mul,far_signed]
    norm_num
  have hn : -v ∈ box 0 (1/2) := fun j => by simpa using hv j
  have hh := (abs_le.mp (forward_row_bound ho (h.box_subset hv) (h.box_subset hn) i)).2
  rw [← linear_row] at hh
  dsimp only [v,w] at hh
  rw [map_smul,smul_eq_mul,row_aligned] at hh
  linarith

theorem sign_preimages (h : halfBand K) (hi : box z μ ⊆ G '' K) (hp : 0 < μ)
    (w : Word n) : ∃ x y : Euc n, x ∈ Q n ∩ thickHalf n 1 ∧ y ∈ Q n ∩ thickHalf n 1 ∧
    ∀ i, form (inverseRow G μ i) (signedVertex w) = (x i - y i)/2 := by
  let v := μ • signedVertex w
  have hpos (j : Fin n) : |v j| = μ := by
    change |μ * signedVertex w j| = μ
    rw [abs_mul,abs_of_pos hp,far_signed,mul_one]
  have ha : z+v ∈ box z μ := by
    intro j
    change |z j + v j - z j| ≤ μ
    rw [add_sub_cancel_left,hpos]
  have hb : z-v ∈ box z μ := by
    intro j
    change |z j - v j - z j| ≤ μ
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,hpos]
  have hx : G.symm (z+v) ∈ K := by
    obtain ⟨x,hx,he⟩ := hi ha
    rwa [← he,G.symm_apply_apply]
  have hy : G.symm (z-v) ∈ K := by
    obtain ⟨y,hy,he⟩ := hi hb
    rwa [← he,G.symm_apply_apply]
  refine ⟨_,_,h.2 hx,h.2 hy,fun i => ?_⟩
  rw [inverse_row,frame_linear,frame_linear G.symm (z-v),map_add,map_sub]
  dsimp only [v]
  rw [map_smul]
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

end NearCube
