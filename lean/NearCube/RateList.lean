-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.RateRounding
public import NearCube.RateGrid
public import NearCube.TruncatedBody

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

def stepList (a : ℝ) (D : Finset (Euc m)) : Prop :=
  0 ∉ D ∧ ∀ x ∈ Q m, ∃ d ∈ D, x + d ∈ interior (truncated m a)

def gridStep (V : Fin m → Mesh N) : Euc m := -((1-1/(N:ℝ)) • cellPoint V)

theorem grid_step_ne (hm : 0 < m) (hN : 1 < N) (V : Fin m → Mesh N) :
    gridStep V ≠ 0 := by
  have ht : 0 < 1-1/(N:ℝ) :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast hN))
  exact neg_ne_zero.mpr (smul_ne_zero ht.ne' (cell_point_ne hm (by omega) V))

theorem grid_step_valid {Y V : Fin m → Mesh (4*m)} (hm : 0 < m) (hY : upperMesh (N := 4*m) x Y)
    (hv : meshValid Y V) (hc : meshCost Y V ≤ a*m-1) :
    x + gridStep V ∈ interior (truncated m a) := by
  have hn : 0 < 4*m := by omega
  have ht : 1 < ((4*m:ℕ):ℝ) := by exact_mod_cast (show 1 < 4*m by omega)
  have hstep : 0 < 1-1/((4*m:ℕ):ℝ) :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr ht)
  apply trunc_interior
  · intro i
    change |x i - (1-1/((4*m:ℕ):ℝ))*cellValue (V i)| < 1
    rw [(hY i).1]
    exact point_step hn (hv i) (abs_nonneg _) (hY i).2.1 hstep
      (sub_lt_self _ (by positivity))
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ => cost_step hn hY V i
  rw [Finset.sum_add_distrib,Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  have he : (m:ℝ) * (2 * (1/((4*m:ℕ):ℝ))) = 1/2 := by push_cast; field_simp; ring
  rw [he] at hu
  exact hu.trans_lt (by unfold meshCost at hc; linarith)

theorem mesh_to_list (hm : 0 < m) {U : Finset (Fin m → Mesh (4*m))} (hu : meshCode a U) :
    ∃ D, stepList (m := m) a D ∧ D.card ≤ U.card := by
  refine ⟨U.image gridStep,⟨?_,?_⟩,Finset.card_image_le⟩
  · intro h
    obtain ⟨V,_,hv⟩ := Finset.mem_image.mp h
    exact grid_step_ne hm (by omega) V hv
  intro x hx
  obtain ⟨Y,hY⟩ := round_mesh (show 0 < 4*m by omega) hx
  obtain ⟨V,hV,hv,hc⟩ := hu Y
  exact ⟨_,Finset.mem_image_of_mem _ hV,grid_step_valid hm hY hv hc⟩

theorem step_universal (hm : 0 < m) (ha : 0 < a) (h : stepList a D) : truncLists m a D := by
  apply (trunc_lists_iff hm ha h.1).mpr
  intro x hx
  obtain ⟨d,hd,hh⟩ := h.2 x hx
  exact ⟨d,hd,fun he => h.1 (he ▸ hd),1,one_pos,by rwa [one_smul]⟩

end NearCube
