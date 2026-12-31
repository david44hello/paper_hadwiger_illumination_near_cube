-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshRound
public import NearCube.MeshProduct
public import NearCube.RateDirection
public import NearCube.TruncatedBody

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

theorem direction_targets (hm : 0 < m) (ha : 0 < a) (hx : x ≠ 0) :
    ∃ Y : Fin (2*m) → Fin m → Mesh m, ∀ V : Fin m → Mesh m,
      Illuminates (truncated m a) x (cellPoint V) →
      ∃ j, meshValid (Y j) V ∧ meshCost (Y j) V ≤ a*m+2 := by
  obtain ⟨M,p,g,hM,hg,⟨l,hl⟩,he⟩ := mesh_normalize hm hx
  have hp : 0 < (m:ℝ) := by positivity
  have h0 (j : Fin (2*m)) (i : Fin m) : 0 ≤ g i * (j.val/m:ℝ) :=
    mul_nonneg (hg i).1 (by positivity)
  choose Y hY hu hd using fun j i => round_below hm (h0 j i) (p i)
  refine ⟨Y,?_⟩
  rintro V ⟨_,t,ht,hs⟩
  obtain ⟨h1,h2⟩ := trunc_strict hm ha hs
  let err := fun i => |cellValue (V i) - meshSign (p i) * (g i * (t*M))|
  have herr (i) : |(cellPoint V + t • x) i| = err i := by
    change |cellValue (V i) + t * x i| = _
    rw [he,← sub_eq_add_neg]
  have hev (i) : err i < 1 := (herr i).symm.trans_lt (h1 i)
  have ht' : t*M < 2 := by
    have hu' := hev l
    unfold err at hu'
    rw [hl,one_mul,abs_sub_comm] at hu'
    have h3 := abs_sub_abs_le_abs_sub (meshSign (p l) * (t*M)) (cellValue (V l))
    rw [abs_mul,mesh_sign_abs,one_mul,abs_of_pos (mul_pos ht hM),cell_abs] at h3
    linarith [(cell_level_mem hm (V l)).2]
  obtain ⟨j,hj,hj'⟩ := mesh_step_bound hm (mul_pos ht hM) ht'
  have hstep (i) : meshAllows (Y j i) (V i) ∧ cellError (Y j i) (V i) ≤ err i + 2*(1/(m:ℝ)) := by
    have hu' := mul_le_mul_of_nonneg_left hj' (hg i).1
    have hh : g i * (t*M) ≤ g i * (j.val/m:ℝ) + 1/m := by
      rw [mul_add] at hu'
      exact hu'.trans (add_le_add (le_refl _) (mul_le_of_le_one_left (by positivity) (hg i).2))
    have H := lower_cell (v := V i) hm (h0 j i) (mul_le_mul_of_nonneg_left hj (hg i).1)
      hh (hu j i) (hd j i) (by rw [hY]; exact hev i)
    rw [hY] at H
    exact H
  refine ⟨j,fun i => (hstep i).1,?_⟩
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hstep i).2)).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun i _ => herr i)] at h2
  exact add_le_add h2.le (le_of_eq (by field_simp))

end NearCube
