-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ClosedLoss

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {F : Set (Euc m)} {x z : Euc m} {v u c : Word m}
  {i j : Fin m} {a : Coords m} {δ : ℝ}

theorem single_live (hm : 3 ≤ m) (c v : Word m) :
    ∃ i j : Fin m, i ≠ j ∧ flipAt v i ≠ c ∧ flipAt v j ≠ c := by
  let L := Finset.univ.filter (fun i => flipAt v i = c)
  have h : L.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj =>
    flip_bit_inj v ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  have hh : 1 < Lᶜ.card := by rw [Finset.card_compl,Fintype.card_fin]; omega
  obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp hh
  exact ⟨i,j,hne,by simpa [L] using hi,by simpa [L] using hj⟩

theorem single_arrows (hm : 3 ≤ m) (c : Word m) :
    ∃ π : Word m → Fin m, (∀ v, v ≠ c → flipAt v (π v) ≠ c) ∧
      ∀ v, v ≠ c → π (flipAt v (π v)) ≠ π v := by
  have hs : separated 2 {c} := by simp [separated]
  have hn (v : Word m) (_ : v ∉ ({c}:Finset _)) : hasNeighbor {c} v := by
    obtain ⟨i,_,_,hi,_⟩ := single_live hm c v
    exact ⟨i,by simpa using hi⟩
  have hstar (v : Word m) : ¬ starCenter {c} v := by
    intro h
    let i : Fin m := ⟨0,by omega⟩
    obtain ⟨p,q,hpq,hp,hq⟩ := single_live hm c (flipAt v i)
    have hh := (h.2 i).2.2
    exact hpq ((of_not_not fun hpi => hp (Finset.mem_singleton.mp (hh p hpi))).trans
      (of_not_not fun hqi => hq (Finset.mem_singleton.mp (hh q hqi))).symm)
  let i : Fin m := ⟨0,by omega⟩
  obtain ⟨π,hπ⟩ := arrow_choice hm hs hn ∅ (fun _ => ⟨i,i,fun _ => 1⟩)
  refine ⟨π,fun v hv => fun he => hπ.1 v (by simpa using hv) (by simpa using he),?_⟩
  intro v hv he
  exact (hπ.2.2 v (by simpa using hv) he).elim (hstar _) (hstar _)

end NearCube
