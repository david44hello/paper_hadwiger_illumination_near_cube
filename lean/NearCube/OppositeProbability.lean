-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OppositeMass

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {f g : Word m → Fin m}

def pairHit (b : Word m) (H : Finset (Fin m)) (D : Finset (Word m)) (f : Word m → Fin m) :=
  ∃ v ∈ pairSet b H D, f v ∈ H ∧ f (opposite H v) ∈ H

def pairFail (b : Word m) (H : Finset (Fin m)) (D : Finset (Word m)) :=
  Finset.univ.filter (fun f => ¬ pairHit b H D f)

theorem pair_failure (hk : 31 ≤ k) (hm : m = 3*k) (hh : H.card = pairBits k)
    (hd : separated 5 D) (b : Word m) :
    ((pairFail b H D).card:ℝ) ≤
      (Fintype.card (Word m → Fin m):ℝ) * Real.exp (-(m*(6/5):ℝ)) := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < H.card by unfold pairBits at hh; omega)
  let R := (Finset.univ : Finset (Fin m × Fin m))
  let S := Fintype.piFinset fun w : ↥(lowWords i) => R \ pairChoices b H D i w
  let E := fun f : Word m → Fin m => fun w : ↥(lowWords i) => (f w.val, f (opposite H w.val))
  have hsub : (pairFail b H D).image E ⊆ S := by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
    refine Fintype.mem_piFinset.mpr fun w => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro hw
    unfold pairChoices at hw
    split at hw
    · rename_i hp
      exact (Finset.mem_filter.mp hf).2 ⟨w.val,hp,Finset.mem_product.mp hw⟩
    exact Finset.notMem_empty _ hw
  have he := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (encode_injective hi)] at he
  have hc := half_count (C := Finset.univ) hi (fun _ _ => Finset.mem_univ _)
  rw [Finset.inter_univ,Finset.card_univ] at hc
  have hpow : (R.card:ℝ)^Fintype.card ↥(lowWords i) = (Fintype.card (Word m → Fin m):ℝ) := by
    simp only [R,Finset.card_univ,Fintype.card_prod,Nat.cast_mul,Fintype.card_coe,
      Fintype.card_fun,Nat.cast_pow,← sq,← pow_mul,Nat.mul_comm 2,hc]
  apply le_trans (by exact_mod_cast he : ((pairFail b H D).card:ℝ) ≤ S.card)
  rw [← hpow]
  exact product_failure (show R.Nonempty from ⟨(i,i),Finset.mem_univ _⟩)
    (pairChoices b H D i) (fun _ => Finset.subset_univ _) (pair_mass hk hm hh hi hd b)

end NearCube
