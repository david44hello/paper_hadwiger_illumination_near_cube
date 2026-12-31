-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SlabChoice
public import NearCube.SlabDual
public import NearCube.SlabScaling
public import NearCube.SlabColumn
public import NearCube.SlabGram
public import NearCube.SlabSelect
public import NearCube.LocalData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {w : Coords n} {S : SlabSigns n} {b μ p : ℝ}
  {M : Euc n ≃ₗ[ℝ] Euc n} {D : Fin n → Four → ℝ}

/-- The test uses the column of the inverse slab map indexed by the large
entry. Its two-coordinate adjustment costs no total pairing. -/
theorem slab_no_stretch (hw : lightWeights w) (hs : balancedSlabs w S)
    (hb : 1/Real.sqrt 2 ≤ b) (hμ : b < μ)
    (hi : box 0 μ ⊆ M '' slabs w S b) (ho : M '' slabs w S b ⊆ Q n)
    (hi' : box 0 b ⊆ slabs w S b) : False := by
  have hb' : 0.7071 ≤ b := root_interval.1.le.trans hb
  have hμ' : 0 < μ := by linarith
  have hq : slabs w S b ⊆ Q n := fun _ hx => hx.1
  obtain ⟨e,he⟩ := slab_select (M := M) hb hμ (hi.trans (Set.image_mono hq))
    ((Set.image_mono hi').trans ho)
  let P := dualColumn w S M
  choose Y D hY hD hdelta using fun i : Fin n => slab_choice (P (e i))
  have hrow (j : Fin n) : M (testVector S D (P j)) j ≤ mass4 (P j) := by
    obtain ⟨i,rfl⟩ := e.surjective j
    have hh := slab_column hw hs hD _ (hY i)
    apply slab_step_bound hw hs hb' ho _ (hY i) i _
      (hb'.trans (hμ.le.trans (he i))) (fun l => (hh l).1)
      ((hh i).2 (hdelta i))
    exact slab_gram hw hs hD _ (hY i)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hrow j)
  have hlt := dual_mass hμ' hμ hi
  have heq := dual_pair hw hs M hD
  exact hlt.not_ge (heq.symm.trans_le hsum)

end NearCube
