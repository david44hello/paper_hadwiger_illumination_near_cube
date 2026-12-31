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

theorem cross_exclude (hK : IsConvexBody K) (ho : K ⊆ Q n) (hl : crossLights K)
    (hh : crossParams A h B g) (hx : x ∈ frontier K) (hj : j ≠ i)
    (hn : orthant (flipAt v j) x)
    (ht : blocksTest K v x i j A h) (ht' : blocksTest K (flipAt v i) x i j B g)
    (hd : ∀ l, l ≠ i → l ≠ j → ¬ Illuminates K (diagonal (flipAt (flipAt v j) l)) x) :
    False := by
  have hQ := ho (hK.frontier_subset hx)
  have hm (l) (hli : l ≠ i) (hlj : l ≠ j) : 0.316 ≤ reflectAt v x l := by
    by_contra! hbad
    apply hd l hli hlj
    let u := flipAt v j
    have heq : diagonal (flipAt u l) = inward u (singleTest l l 0 1) := by
      ext k
      by_cases hk : k = l
      · subst k
        cases h : u l <;> simp [inward,singleTest,diagonal,signedVertex,flipAt,h]
      · simp [inward,singleTest,diagonal,signedVertex,flipAt,hk]
    rw [heq]
    refine hl u x hx _ 0.5 (by norm_num) ?_
    rw [overflow,Finset.sum_eq_single l]
    · have he : reflectAt u x l = reflectAt v x l := by
        simp [u,reflectAt,signedVertex,flipAt,hlj]
      simp only [singleTest,eq_self,ite_true,max_lt_iff,sub_lt_iff_lt_add,abs_lt]
      exact ⟨⟨by linarith [show 0 ≤ reflectAt u x l from hn l],by linarith⟩,by norm_num⟩
    · intro k _ hk
      have hk0 : 0 ≤ reflectAt u x k := hn k
      have hk1 := (abs_le.mp (reflected_bound u hQ k)).2
      apply max_eq_right
      simp only [singleTest,ite_eq_right hk,sub_nonpos,abs_le]
      constructor <;> linarith
    · simp
  have hj' : reflectAt v x j ≤ 0 := by
    have he : reflectAt (flipAt v j) x j = - reflectAt v x j := by
      unfold reflectAt signedVertex flipAt
      cases h : v j <;> simp [h]
    linarith [hn j]
  have hstep (u : Word n) (a b t : ℝ) (hu : u = v ∨ u = flipAt v i)
      (ht0 : 0.5 ≤ t) (ht1 : t ≤ 0.65)
      (ht2 : 0.184 < t*b) (ht3 : t*b ≤ 0.5)
      (hcoord : |reflectAt u x i - t*(1-a)| ≤ 1/2)
      (hmiss : blocksTest K u x i j a b) : False := by
    apply hmiss
    refine hl u x hx _ t (by linarith) ?_
    have he (l : Fin n) (h : l ≠ i) : reflectAt u x l = reflectAt v x l := by
      rcases hu with rfl | rfl
      · rfl
      · simp [reflectAt,signedVertex,flipAt,h]
    rw [overflow,Finset.sum_eq_single j]
    · have h0 := (abs_le.mp (reflected_bound u hQ j)).1
      simp only [singleTest,eq_self,ite_true,max_lt_iff,sub_lt_iff_lt_add,abs_lt]
      exact ⟨⟨by linarith,by linarith [he j hj]⟩,by norm_num⟩
    · intro l _ hlj
      apply max_eq_right
      apply sub_nonpos.mpr
      by_cases hli : l = i
      · subst l; simpa [singleTest,hlj] using hcoord
      have hu' := (abs_le.mp (reflected_bound u hQ l)).2
      simp only [singleTest,ite_eq_right hlj,ite_eq_right hli,abs_le]
      constructor <;> linarith [hm l hli hlj,he l hli]
    · simp
  have hf : reflectAt (flipAt v i) x i = - reflectAt v x i := by
    unfold reflectAt signedVertex flipAt
    cases h : v i <;> simp [h]
  have h1 := (abs_le.mp (reflected_bound v hQ i)).2
  have h2 := (abs_le.mp (reflected_bound (flipAt v i) hQ i)).2
  rcases hh with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · by_cases hi : 0.083 ≤ reflectAt v x i
    · exact hstep v _ _ 0.583 (.inl rfl) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (abs_le.mpr ⟨by linarith,by linarith⟩) ht
    by_cases ha : reflectAt (flipAt v i) x i ≤ 0.91
    · exact hstep _ _ _ 0.54 (.inr rfl) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (abs_le.mpr ⟨by linarith,by linarith⟩) ht'
    exact hstep _ _ _ 0.65 (.inr rfl) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (abs_le.mpr ⟨by linarith,by linarith⟩) ht'
  · by_cases hi : 0.083 ≤ reflectAt (flipAt v i) x i
    · exact hstep _ _ _ 0.583 (.inr rfl) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (abs_le.mpr ⟨by linarith,by linarith⟩) ht'
    by_cases ha : reflectAt v x i ≤ 0.91
    · exact hstep v _ _ 0.54 (.inl rfl) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (abs_le.mpr ⟨by linarith,by linarith⟩) ht
    exact hstep v _ _ 0.65 (.inl rfl) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (abs_le.mpr ⟨by linarith,by linarith⟩) ht
  · have hs (u) (hu : u = v ∨ u = flipAt v i) (hu' : 0 ≤ reflectAt u x i)
        (hm' : blocksTest K u x i j 0.147 0.315) : False := by
      have hu1 := (abs_le.mp (reflected_bound u hQ i)).2
      by_cases ha : reflectAt u x i ≤ 0.99
      · exact hstep u _ _ 0.585 hu (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (abs_le.mpr ⟨by linarith,by linarith⟩) hm'
      exact hstep u _ _ 0.6 hu (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (abs_le.mpr ⟨by linarith,by linarith⟩) hm'
    rcases le_total 0 (reflectAt v x i) with h|h
    · exact hs _ (.inl rfl) h ht
    exact hs _ (.inr rfl) (by linarith) ht'

end NearCube
