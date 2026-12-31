-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SlabData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {w : Coords n} {S : SlabSigns n} {b μ p : ℝ}
  {M : Euc n ≃ₗ[ℝ] Euc n} {D : Fin n → Four → ℝ}

theorem slab_choice (q : Four → ℝ) :
    ∃ (y : ℝ) (δ : Four → ℝ), spread q y ∧ adjustment δ ∧
      (∑ a, |q a| * δ a) = -y := by
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ (fun i => |q i|) Finset.univ_nonempty
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ (fun i => |q i|) Finset.univ_nonempty
  let y := |q b| - |q a|
  let δ := fun l => (if l = a then (1:ℝ) else 0) - (if l = b then (1:ℝ) else 0)
  refine ⟨y,δ,⟨sub_nonneg.mpr (ha b (Finset.mem_univ _)),?_,?_⟩,⟨a,b,fun _ => rfl⟩,?_⟩
  · intro i
    have hs := Finset.sum_le_sum (s := Finset.univ.erase b)
      (fun j _ => ha j (Finset.mem_univ _))
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b),
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    norm_num [Four] at hs
    unfold mass4 y
    linarith [hb i (Finset.mem_univ _)]
  · exact fun i j => sub_le_sub (hb i (Finset.mem_univ _)) (ha j (Finset.mem_univ _))
  · simp [δ,mul_sub,Finset.sum_sub_distrib,mul_ite,y]

end NearCube
