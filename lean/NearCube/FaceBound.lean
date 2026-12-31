-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FaceLift
public import NearCube.FaceProjection
public import NearCube.FaceDecomp
public import NearCube.StrictSigns
public import HadwigerChromatic.Core.PlanarCross

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k d : ℕ}

theorem diagonal_card (m : ℕ) : (diagonals m).card = 2^m := by
  have hinj : Function.Injective (@diagonal m) := by
    intro u v h
    funext i
    have eq := congrArg (fun x : Euc m => x i) h
    change -(if u i then (1:ℝ) else -1) = -(if v i then (1:ℝ) else -1) at eq
    cases hu : u i <;> cases hv : v i <;> first | rfl | norm_num [hu,hv] at eq
  rw [diagonals, Finset.card_image_of_injective _ hinj]
  simp [Word]

theorem diagonal_universal (hk : 1 ≤ k) (hm : 3*k < m) :
    universal (faceFamily m k) (diagonals m) := by
  constructor
  · intro h
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h
    let i : Fin m := ⟨0, by omega⟩
    have eq := congrArg (fun x : Euc m => x i) hw
    change -(if w i then (1 : ℝ) else -1) = 0 at eq
    split at eq <;> norm_num at eq
  intro F hF z hz
  have zF := (face_body hk (by omega) hF).frontier_subset hz
  obtain ⟨H,t,x,y,hH,ht,ht',hx,hy,he,hb⟩ :=
    face_decomp (k := k) (by omega) hF.2.2.1 (fill_projection hF) zF
  obtain ⟨w,hw⟩ := strict_signs hk hm hF.2.1
    (fun _ => core_inside hk (by omega) hF) H hH t ht ht' x y hx hy he hb
  exact ⟨diagonal w, Finset.mem_image_of_mem _ (Finset.mem_univ w), hw⟩

/-- Face contacts over an arbitrary positive-dimensional base in the strict range. -/
theorem above_three (hd : 1 ≤ d) (hk : 1 ≤ k) (hm : 3*k < m)
    {B : Set (Euc d)} {K : Set (Euc d × Euc m)} (h : faceHyp k B K) :
    illuminationNumber K ≤ 2^m * illuminationNumber B := by
  simpa only [diagonal_card] using lift_faces hd hk (by omega) h (diagonal_universal hk hm)

theorem planar_of_product_bound {B : Set (Euc 2)} {K : Set (Euc 2 × Euc m)}
    (hB : IsConvexBody B) (hp : ¬ IsParallelotope B)
    (hb : illuminationNumber K ≤ 2^m * illuminationNumber B) :
    illuminationNumber K ≤ 3*2^m ∧ 3*2^m < 2^(m+2) := by
  obtain ⟨hu,he,_⟩ := levi_planar_illumination hB
  have hne : illuminationNumber B ≠ 4 := fun h => hp (he.mp h)
  constructor
  · rw [Nat.mul_comm 3]
    exact hb.trans (Nat.mul_le_mul_left _ (by omega))
  · rw [pow_add, Nat.mul_comm 3]
    exact Nat.mul_lt_mul_of_pos_left (by norm_num) (by positivity)

theorem planar_above_three (hk : 1 ≤ k) (hm : 3*k < m)
    {B : Set (Euc 2)} {K : Set (Euc 2 × Euc m)} (h : faceHyp k B K)
    (hp : ¬ IsParallelotope B) :
    illuminationNumber K ≤ 3*2^m ∧ 3*2^m < 2^(m+2) :=
  planar_of_product_bound h.1 hp (above_three (by decide) hk hm h)

end NearCube
