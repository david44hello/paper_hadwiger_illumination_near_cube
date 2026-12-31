-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodePerfect

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m h a q k : ℕ} {S T U C : Finset (Word m)} {F : Set (Euc m)} {c : Bool}

def tripleWord (i : Fin (m/3+1)) : Word m := fun j => decide (j.val < 3*i.val)

theorem triple_dist {i j : Fin (m/3+1)} (hij : i < j) :
    3 ≤ hammingDist (tripleWord (m := m) i) (tripleWord j) := by
  have hi : i.val < j.val := hij
  let f : Fin 3 → Fin m := fun r => ⟨3*i.val + r.val,by omega⟩
  have h : (Finset.univ : Finset (Fin 3)).card ≤
      (Finset.univ.filter fun k => tripleWord (m := m) i k ≠ tripleWord j k).card := by
    apply Finset.card_le_card_of_injOn f
    · intro r _
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have h1 : ¬(3*i.val + r.val < 3*i.val) := by omega
      have h2 : 3*i.val + r.val < 3*j.val := by omega
      simp [tripleWord,f,h1,h2]
    intro r _ s _ he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  rwa [Finset.card_univ,Fintype.card_fin] at h

theorem triple_code (m : ℕ) : m/3+1 ≤ codeSize m := by
  let f := tripleWord (m := m)
  have hd (i j) (hne : i ≠ j) : 3 ≤ hammingDist (f i) (f j) := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact triple_dist h
    rw [hammingDist_comm]; exact triple_dist h
  have hi : Function.Injective f := by
    intro i j he
    by_contra hne
    have := hd i j hne
    simp [he] at this
  have hs : separated 3 (Finset.univ.image f) := by
    intro v hv w hw hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    exact hd i j (fun he => hne (congrArg f he))
  have := code_le_max hs
  rwa [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin] at this

theorem small_packing (hm : 3 ≤ m) (ha : a < (m+1)^2/4) :
    a/m ≤ codeSize (m-1) := by
  refine le_trans ?_ (triple_code (m-1))
  by_contra! hn
  have h1 : m + 3 ≤ 3 * (a/m) := by omega
  have h2 := Nat.div_mul_le_self a m
  have h3 : 4*a < (m+1)^2 := by omega
  nlinarith [Nat.mul_le_mul_right m h1]

end NearCube
