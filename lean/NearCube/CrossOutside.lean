-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LocalLight

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {w v : Word n} {i j : Fin n} {x y p : Euc n}
  {r a A h δ γ η C q β B g : ℝ}

theorem cross_outside (hK : IsConvexBody K) (ho : K ⊆ Q n) (hl : crossLights K)
    (hh : crossParams A h B g) (hx : x ∈ frontier K) (hn : orthant v x)
    (ht : ∀ j, j ≠ i → blocksTest K v x i j A h)
    (hd : doubleMiss K v i x) :
    ∀ j, j ≠ i → depth v x j ≤ 0.184 + (0.5/(1-A))*h := by
  have hu (k) : reflectAt v x k ≤ 1 :=
    (abs_le.mp (reflected_bound v (ho (hK.frontier_subset hx)) k)).2
  have hpair (j l) (hj : j ≠ i) (hl' : l ≠ i) (hlj : l ≠ j) :
      0.316 ≤ reflectAt v x j + reflectAt v x l := by
    by_contra! hbad
    apply hd j hj l hl' hlj
    let m : Coords n := fun k => if k = j ∨ k = l then -1 else 1
    have heq : diagonal (flipAt (flipAt v j) l) = inward v m := by
      ext k
      by_cases hk : k = l
      · subst k
        cases h : v l <;> simp [diagonal,inward,flipAt,m,signedVertex,hlj,h]
      by_cases hk' : k = j
      · subst k
        cases h : v j <;> simp [diagonal,inward,flipAt,m,signedVertex,hlj.symm,h]
      simp [diagonal,inward,flipAt,m,signedVertex,hk,hk']
    rw [heq]
    refine hl v x hx _ 0.5 (by norm_num) ?_
    let f : Coords n := fun k => max (|reflectAt v x k - 0.5*m k| - 1/2) 0
    have hf (k : Fin n) : f k =
        (if k=j then reflectAt v x k else 0) + (if k=l then reflectAt v x k else 0) := by
      have h0 := hn k
      have h1 := hu k
      by_cases hk : k = l
      · subst k
        simp only [f,m,eq_self,ite_true,or_true,ite_eq_right hlj,zero_add]
        rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
        ring
      by_cases hk' : k = j
      · subst k
        simp only [f,m,eq_self,ite_true,true_or,ite_eq_right hlj.symm,add_zero]
        rw [abs_of_nonneg (by linarith),max_eq_left (by linarith)]
        ring
      simp only [f,m,ite_eq_right hk,ite_eq_right hk',ite_eq_right (not_or.mpr ⟨hk',hk⟩),add_zero]
      exact max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨by linarith,by linarith⟩))
    change (∑ k, f k) < _
    simp only [hf,Finset.sum_add_distrib]
    simpa using hbad
  let t : ℝ := 0.5/(1-A)
  have hnum : 0.5 ≤ t ∧ t ≤ 0.65 ∧ t*(1-A) = 0.5 ∧ 0 < h ∧
      0.184 + t*h ≤ 0.406 := by
    rcases hh with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;>
      norm_num [t]
  obtain ⟨ht1,ht2,hte,hh0,hm⟩ := hnum
  have test (j : Fin n) (hj : j ≠ i)
      (hgood : ∀ l, l ≠ i → l ≠ j → 0.158 ≤ reflectAt v x l) :
      depth v x j ≤ 0.184 + t*h := by
    by_contra! hbad
    apply ht j hj
    refine hl v x hx _ t (by linarith) ?_
    rw [overflow,Finset.sum_eq_single j]
    · rw [max_lt_iff,sub_lt_iff_lt_add]
      unfold depth at hbad
      simp only [singleTest,eq_self,ite_true,abs_lt]
      have ht0 : 0 < t*h := mul_pos (by linarith) hh0
      exact ⟨⟨by linarith [hn j],by linarith⟩,by norm_num⟩
    · intro l _ hlj
      apply max_eq_right
      rw [sub_nonpos, abs_le]
      have h1 := hu l
      by_cases hli : l = i
      · subst l
        simp only [singleTest,ite_eq_right hlj,eq_self,ite_true,hte]
        constructor <;> linarith [hn i]
      simp only [singleTest,ite_eq_right hlj,ite_eq_right hli]
      constructor <;> linarith [hgood l hli hlj]
    · simp
  intro j hj
  apply test j hj
  intro l hli hlj
  by_contra! hbad
  have h' := test l hli (fun k hki hkl => by linarith [hpair l k hli hki hkl])
  unfold depth at h'
  linarith

end NearCube
