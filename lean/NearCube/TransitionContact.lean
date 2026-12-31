-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TransitionLayer

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

theorem leaf_contact {l : Fin n} (h : i ≠ j)
    (hv : flipAt c l ∈ flipSet (flipAt (flipAt c i) j)) : l = i ∨ l = j := by
  by_contra! hn
  have he : flipAt (flipAt c i) j l = c l := by simp [flipAt,hn.1,hn.2]
  have ht := flip_growth (v := c) (c := flipAt (flipAt c i) j) he.symm
  rw [flip_exact_one.mp hv,hammingDist_comm c,flip_second c h] at ht
  omega

theorem pairs_apart {p q : Fin n} (h : i ≠ j) (h' : p ≠ q)
    (hip : i ≠ p) (hiq : i ≠ q) (hjp : j ≠ p) (hjq : j ≠ q)
    (hv : v ∈ flipSet (flipAt (flipAt c i) j))
    (hv' : v ∈ flipSet (flipAt (flipAt c p) q)) : False := by
  let x := flipAt (flipAt c i) j
  let y := flipAt (flipAt c p) q
  have hd : hammingDist x y ≤ 2 := (hammingDist_triangle x v y).trans
    (by rw [flip_exact_one.mp (flip_reverse hv), flip_exact_one.mp hv'])
  have hs : ({i,j,p,q} : Finset (Fin n)) ⊆ Finset.univ.filter fun k => x k ≠ y k := by
    intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl <;>
      simp [x,y,flipAt,h,hip,hiq,hjp,hjq,h',Ne.symm h,Ne.symm h',Ne.symm hip,Ne.symm hjp,Ne.symm hiq,Ne.symm hjq]
  have hh : ({i,j,p,q} : Finset (Fin n)).card ≤ 2 := (Finset.card_le_card hs).trans hd
  simp [h,h',hip,hiq,hjp,hjq] at hh

end NearCube
