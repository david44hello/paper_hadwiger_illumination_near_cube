-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FairFlip

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F G : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y : Fin m → Mesh N} {w u : Word m} {S : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {P : Word m → ℝ} {c : Bool} {r t T ε η β : ℝ}

theorem corner_approx (h0 : (0:Euc m) ∈ F) (ht : 0 < T) (c : Bool) (w : Word m) (i : Fin m) :
    ∃ x ∈ F, ∀ j, |x j - signedVertex w j| ≤ T + badPair (byParity (farWords F T) c) w i +
      (if i = j then 2 else 0) := by
  let S := byParity (farWords F T) c
  let v := if oddWord w = c then w else flipAt w i
  have hv : oddWord v = c := by
    unfold v
    split
    · assumption
    rename_i he
    rw [odd_flip]
    cases h : oddWord w <;> cases c <;> simp [h] at he ⊢
  have hp := bad_nonneg S w i
  by_cases hs : v ∈ S
  · have hh : 1 ≤ badPair S w i := by
      unfold v at hs
      unfold badPair
      split_ifs at * <;> first | contradiction | norm_num
    refine ⟨0,h0,fun j => ?_⟩
    change |0 - meshSign (w j)| ≤ T + badPair S w i + _
    rw [zero_sub,abs_neg,mesh_sign_abs]
    split <;> linarith
  have hn : v ∉ farWords F T := fun h => hs (in_parity.mpr ⟨h,hv⟩)
  simp only [farWords,Finset.mem_filter,Finset.mem_univ,true_and] at hn
  push Not at hn
  obtain ⟨x,hx,h⟩ := hn
  refine ⟨x,hx,?_⟩
  intro j
  change _ ≤ T + badPair S w i + _
  have hh : |signedVertex v j - signedVertex w j| ≤ if i = j then (2:ℝ) else 0 := by
    split
    · change |meshSign (v j) - meshSign (w j)| ≤ _
      apply (abs_sub _ _).trans
      rw [mesh_sign_abs,mesh_sign_abs];norm_num
    rename_i he
    have h1 : v j = w j := by unfold v;split <;> simp [flipAt,Ne.symm he]
    simp [signedVertex,h1]
  linarith [abs_sub_le (x j) (signedVertex v j) (signedVertex w j),h j]

end NearCube
