-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TrialData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ}

theorem trial_strict {F : Set (Euc m)} {a : Coords m} {x d : Euc m}
    (ha : a ≠ 0) (hx : ∀ y ∈ F, form a y ≤ form a x)
    (hd : Illuminates F d x) : form a d < 0 := by
  obtain ⟨_,s,hs,hy⟩ := hd
  let y := x + s • d
  let v : Euc m := WithLp.toLp 2 a
  have hv : 0 < form a v := by
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    change 0 < ∑ j, a j * a j
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩
  let f : ℝ → Euc m := fun t => y + t • v
  have hf : Continuous f := by unfold f; fun_prop
  have h0 : f 0 ∈ interior F := by simpa [f,y] using hy
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, f t ∈ interior F :=
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (isOpen_interior.eventually_mem h0)
  obtain ⟨t,hi,hpos⟩ := (ht.and self_mem_nhdsWithin).exists
  have hp : 0 < t := hpos
  have he := hx (f t) (interior_subset hi)
  simp only [f,y,map_add,map_smul,smul_eq_mul] at he
  apply neg_of_mul_neg_right _ hs.le
  linarith [mul_pos hp hv]

end NearCube
