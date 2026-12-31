-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)}
  {x z : Euc m} {v u : Word m} {i j : Fin m} {A : Finset (Word m)}

theorem open_base {p : Euc n} (hp : p ∈ unitCube n) {b : Word n}
    (hb : trialAgrees b p) :
    (∃ t : ℝ, 0 < t ∧ p + t • diagonal b ∈ interior (unitCube n)) ∧
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ q ∈ unitCube n, t • cubeCorner b + (1-t) • q = p := by
  have h1 (i : Fin n) : ∀ᶠ t : ℝ in 𝓝[>] 0, t < if b i then p i else 1-p i := by
    have hpos : 0 < (if b i then p i else 1-p i) := by
      split
      · rename_i h
        exact lt_of_le_of_ne (hp i).1 (fun hh => by simp [(hb i).1 hh.symm] at h)
      · rename_i h
        exact sub_pos.mpr (lt_of_le_of_ne (hp i).2 (fun hh => h ((hb i).2 hh)))
    exact mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hpos)
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))
  obtain ⟨t,⟨ht,ht'⟩,hi⟩ := (h2.and (Filter.eventually_all.mpr h1)).exists
  constructor
  · refine ⟨t,ht,mem_interior.mpr ⟨⋂ i : Fin n, {x : Euc n | x i ∈ Set.Ioo (0:ℝ) 1},
      ?_,?_,?_⟩⟩
    · exact fun x hx i => Set.Ioo_subset_Icc_self (mem_iInter.mp hx i)
    · exact isOpen_iInter_of_finite fun i =>
        isOpen_Ioo.preimage (show Continuous (fun x : Euc n => x i) by fun_prop)
    refine mem_iInter.mpr fun i => ?_
    have hx := hi i
    obtain ⟨h0,h1⟩ := hp i
    change p i + t * (-(if b i then (1:ℝ) else -1)) ∈ Set.Ioo (0:ℝ) 1
    cases h : b i <;> simp [h] at hx ⊢ <;> constructor <;> linarith
  refine ⟨t,ht,ht',(1-t)⁻¹ • (p - t • cubeCorner b),?_,?_⟩
  · intro i
    change (1-t)⁻¹ * (p i - t * cubeCorner b i) ∈ Set.Icc (0:ℝ) 1
    have hx := hi i
    obtain ⟨h0,h1⟩ := hp i
    have ht0 := sub_pos.mpr ht'
    rw [← div_eq_inv_mul]
    refine ⟨div_nonneg ?_ ht0.le,(div_le_iff₀ ht0).mpr ?_⟩ <;>
      cases h : b i <;> simp [cubeCorner,h] at hx ⊢ <;> linarith
  rw [smul_inv_smul₀ (sub_pos.mpr ht').ne',add_sub_cancel]

end NearCube
