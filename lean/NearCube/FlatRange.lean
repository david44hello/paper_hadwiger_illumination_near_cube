-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeFull
public import NearCube.CodePacking
public import NearCube.FlatPrescribe

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S A T : Finset (Word m)} {r : Word m → Coords m}
  {v w u : Word m} {i j : Fin m} {x z d : Euc m} {t : ℝ} {a : Coords m}

theorem code_subset {k : ℕ} (hk : k ≤ codeSize m) :
    ∃ C : Finset (Word m), C.card = k ∧ separated 3 C := by
  let U := (Finset.univ : Finset (Word m)).powerset.filter (separated 3)
  have he : separated 3 (∅ : Finset (Word m)) := fun v hv => (Finset.notMem_empty v hv).elim
  have hU : U.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _,he⟩⟩
  obtain ⟨D,hD,hd⟩ := Finset.exists_mem_eq_sup U hU Finset.card
  change codeSize m = D.card at hd
  obtain ⟨C,hC,hc⟩ := Finset.exists_subset_card_eq (hk.trans hd.le)
  exact ⟨C,hc,fun v hv w hw => (Finset.mem_filter.mp hD).2 v (hC hv) w (hC hw)⟩

theorem parity_realize {k : ℕ} (hk : k ≤ codeSize m) :
    ∃ T : Finset (Word (m+1)), oneNeighbor T ∧ parityMin T = k := by
  obtain ⟨C,hc,hs⟩ := code_subset hk
  let T := Finset.univ.filter fun v : Word (m+1) => dropBit v ∈ C
  have he (c : Bool) : projectedCode T c = C := by
    ext v
    constructor
    · intro hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp (in_parity.mp hx).1).2
    intro hv
    exact Finset.mem_image.mpr ⟨liftBit c v,by simp [T,hv],drop_lift _ _⟩
  refine ⟨T,projected_one (fun c => (he c).symm ▸ hs),?_⟩
  unfold parityMin
  rw [← projected_card,← projected_card,he,he,hc,min_self]

theorem cuts_range (hm : 3 ≤ m) (k : ℕ) :
    (∃ r : Word m → Coords m, (∀ v i, 0 < r v i ∧ r v i < 1/2) ∧
      illuminationNumber (cutBody Finset.univ r) = k) ↔
    2^(m-1) ≤ k ∧ k ≤ 2^(m-1) + codeSize (m-1) := by
  cases m with
  | zero => omega
  | succ n =>
    rw [Nat.succ_sub_one]
    constructor
    · rintro ⟨r,h,rfl⟩
      rw [cuts_all hm h,Nat.succ_sub_one]
      exact ⟨Nat.le_add_right _ _,Nat.add_le_add (le_refl _) ((min_le_left _ _).trans
        (projected_max (cut_bad_separated hm (cut_small_radii h)) false))⟩
    rintro ⟨hl,hu⟩
    obtain ⟨T,ht,he⟩ := parity_realize (show k-2^n ≤ codeSize n by omega)
    have h (v : Word (n+1)) (i : Fin (n+1)) :
        0 < prescribedRadii T v i ∧ prescribedRadii T v i < 1/2 :=
      ⟨(prescribed_small hm T v i).1,(prescribed_small hm T v i).2.trans_lt (by norm_num)⟩
    refine ⟨prescribedRadii T,h,?_⟩
    rw [cuts_all hm h,prescribe_bad hm (fun _ _ _ => Finset.mem_univ _) ht,he,
      Nat.succ_sub_one,Nat.add_sub_of_le hl]

end NearCube
