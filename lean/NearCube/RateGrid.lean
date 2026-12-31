-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.RateStrip
public import NearCube.MeshGain

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {N m k i j : ℕ} {t a b L ε : ℝ} {v y : Mesh N}

variable {x z : Euc m} {U V Y : Fin m → Mesh N} {D : Finset (Euc m)}

variable {R : ℝ}

theorem full_grid_size (hm : 11 ≤ m) (G : Finset (Fin m → Mesh (4*m))) :
    (G.card:ℝ) < Real.exp (2*(m:ℝ)*Real.log m) := by
  have h : Fintype.card (Fin m → Mesh (4*m)) = (2 * (4*m+1))^m := by simp [Mesh,Fintype.card_fun]
  have hu := (Finset.card_le_univ G).trans_eq h
  have he : 2*(m:ℝ)*Real.log m = m*(↑(2:ℕ)*Real.log m) := by push_cast; ring
  have hp : 0 < m := by omega
  rw [he,Real.exp_natCast_mul,Real.exp_natCast_mul,Real.exp_log (by positivity)]
  exact_mod_cast hu.trans_lt (Nat.pow_lt_pow_left (by nlinarith : 2*(4*m+1) < m^2) hp.ne')

def meshCode (a : ℝ) (U : Finset (Fin m → Mesh N)) : Prop :=
  ∀ Y, ∃ V ∈ U, meshValid Y V ∧ meshCost Y V ≤ a*m-1

def meshSigns (N m : ℕ) : Finset (Fin m → Mesh N) :=
  Finset.univ.image fun w : Word m => fun i => (w i,Fin.last N)

theorem mesh_signs_size (N m : ℕ) : (meshSigns N m).card ≤ 2^m := by
  apply Finset.card_image_le.trans
  simp [Word]

theorem signs_cover (hN : 0 < N) (Y : Fin m → Mesh N) :
    ∃ V ∈ meshSigns N m, meshValid Y V ∧ meshCost Y V = signCost Y := by
  let w : Word m := fun i => (Y i).1
  refine ⟨fun i => meshAtom (Y i),Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩,
    fun i => Or.inl rfl,?_⟩
  exact Finset.sum_congr rfl fun _ _ => atom_cost hN _

theorem mesh_join {M : ℕ} (hN : 0 < N) (hb : b ≤ a) (X : Fin M → Fin m → Mesh N)
    (hh : ∀ Y, a*m-1 < signCost Y → ∃ i, meshHits Y (X i) (b*m-1)) :
    ∃ U : Finset (Fin m → Mesh N), meshCode a U ∧ U.card ≤ 2^m + M := by
  refine ⟨meshSigns N m ∪ Finset.univ.image X,?_,(Finset.card_union_le _ _).trans
    (Nat.add_le_add (mesh_signs_size _ _) (Finset.card_image_le.trans (by simp)))⟩
  intro Y
  rcases le_or_gt (signCost Y) (a*m-1) with h|h
  · obtain ⟨V,hV,h1,h2⟩ := signs_cover hN Y
    exact ⟨V,Finset.mem_union_left _ hV,h1,h2.trans_le h⟩
  obtain ⟨i,hi,hc⟩ := hh Y h
  exact ⟨X i,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),hi,
    hc.trans (sub_le_sub_right (mul_le_mul_of_nonneg_right hb (by positivity)) _)⟩

end NearCube
