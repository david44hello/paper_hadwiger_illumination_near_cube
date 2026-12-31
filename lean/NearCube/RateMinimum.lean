-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.RateList

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {a : ℝ} {D : Finset (Euc m)}

theorem trunc_finite (hm : 0 < m) (ha : 0 < a) :
    ∃ D : Finset (Euc m), stepList a D := by
  let O := fun v : Euc m => {x | x+v ∈ interior (truncated m a)}
  have ho (v) : IsOpen (O v) := isOpen_interior.preimage (continuous_id.add continuous_const)
  have h0 := (trunc_body hm ha).2
  let U := {v : Euc m // v ≠ 0}
  have hcov : Q m ⊆ ⋃ v : U, O v.val := by
    intro x hx
    refine mem_iUnion.mpr ?_
    by_cases he : x = 0
    · let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
      have hh : ∀ᶠ v : Euc m in 𝓝[≠] 0, v ∈ interior (truncated m a) :=
        mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds h0)
      obtain ⟨v,hv,hne⟩ := (hh.and self_mem_nhdsWithin).exists
      exact ⟨⟨v,hne⟩,by simpa [O,he] using hv⟩
    exact ⟨⟨-x,neg_ne_zero.mpr he⟩,by simpa [O] using h0⟩
  obtain ⟨S,hS⟩ := (outer_body m).isCompact.elim_finite_subcover
    (fun v : U => O v.val) (fun v => ho _) hcov
  refine ⟨S.image Subtype.val,?_,?_⟩
  · intro h
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp h
    exact v.property hv
  intro x hx
  obtain ⟨v,hh⟩ := mem_iUnion.mp (hS hx)
  obtain ⟨hv,hx⟩ := mem_iUnion.mp hh
  exact ⟨v.val,Finset.mem_image_of_mem _ hv,hx⟩

theorem universal_minimum (hm : 0 < m) (ha : 0 < a) :
    ∃ D : Finset (Euc m), D.card = universalCount m a ∧ truncLists m a D := by
  obtain ⟨D,hD⟩ := trunc_finite hm ha
  let S := {k : ℕ | ∃ V : Finset (Euc m), V.card = k ∧ truncLists m a V}
  exact Nat.sInf_mem (show S.Nonempty from ⟨_,D,rfl,step_universal hm ha hD⟩)

theorem universal_le_list (h : truncLists m a D) : universalCount m a ≤ D.card :=
  Nat.sInf_le (s := {k : ℕ | ∃ V : Finset (Euc m), V.card = k ∧ truncLists m a V})
    ⟨D,rfl,h⟩

end NearCube
