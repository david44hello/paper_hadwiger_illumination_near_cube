-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ContainerCoords

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

def edgeSegment (P : Set (Euc n)) (x y : Euc n) : Prop :=
  x ≠ y ∧ ∃ f : Euc n →ₗ[ℝ] ℝ, {v ∈ P | ∀ z ∈ P, f z ≤ f v} = segment ℝ x y

private lemma cube_edge_one (b₁ b₂ : Word n)
    (hadj : edgeSegment (unitCube n) (cubeCorner b₁) (cubeCorner b₂)) :
    hammingDist b₁ b₂ = 1 := by
  unfold hammingDist
  obtain ⟨hne, f, hf⟩ := hadj
  have hne_b : b₁ ≠ b₂ := fun h => hne (congrArg cubeCorner h)
  have hge1 : 1 ≤ (Finset.univ.filter fun i => b₁ i ≠ b₂ i).card := by
    rw [Finset.one_le_card]
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne_b; ext i
    by_contra hi
    have : i ∈ Finset.univ.filter (fun j => b₁ j ≠ b₂ j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [hempty] at this; exact Finset.notMem_empty i this
  by_contra hnot1
  have hge2 : 2 ≤ (Finset.univ.filter fun i => b₁ i ≠ b₂ i).card := by omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun k => b₁ k ≠ b₂ k).card)
  have hi' : b₁ i ≠ b₂ i := (Finset.mem_filter.mp hi).2
  have hj' : b₁ j ≠ b₂ j := (Finset.mem_filter.mp hj).2
  let b₃ : Fin n → Bool := Function.update b₁ i (b₂ i)
  let b₄ : Fin n → Bool := Function.update b₂ i (b₁ i)
  have hsum : cubeCorner b₁ + cubeCorner b₂ = cubeCorner b₃ + cubeCorner b₄ := by
    ext k; simp only [PiLp.add_apply, cubeCorner, b₃, b₄]
    by_cases hk : k = i
    · subst hk; simp only [Function.update_self]; ring
    · simp only [Function.update_of_ne hk]
  have hmax : ∀ y ∈ unitCube n, f y ≤ f (cubeCorner b₁) := fun y hy => by
    have hm : cubeCorner b₁ ∈ {x ∈ unitCube n | ∀ w ∈ unitCube n, f w ≤ f x} := by
      rw [hf]; exact left_mem_segment ℝ _ _
    exact hm.2 y hy
  have hf2 : f (cubeCorner b₂) = f (cubeCorner b₁) := by
    have hm1 : cubeCorner b₂ ∈ {x ∈ unitCube n | ∀ w ∈ unitCube n, f w ≤ f x} := by
      rw [hf]; exact right_mem_segment ℝ _ _
    exact le_antisymm (hmax _ (cubeCorner_mem_unitCube b₂)) (hm1.2 _ (cubeCorner_mem_unitCube b₁))
  have hf3_le := hmax _ (cubeCorner_mem_unitCube b₃)
  have hf4_le := hmax _ (cubeCorner_mem_unitCube b₄)
  have hflin : f (cubeCorner b₁) + f (cubeCorner b₂) = f (cubeCorner b₃) + f (cubeCorner b₄) := by
    rw [← map_add, ← map_add, hsum]
  have hf3_eq : f (cubeCorner b₃) = f (cubeCorner b₁) := by linarith
  have hb3_seg : cubeCorner b₃ ∈ segment ℝ (cubeCorner b₁) (cubeCorner b₂) := by
    rw [← hf]
    exact ⟨cubeCorner_mem_unitCube b₃, fun w hw => by rw [hf3_eq]; exact hmax w hw⟩
  have hb3_ne1 : b₃ ≠ b₁ := fun h => hi' (by have := congrFun h i; simpa [b₃] using this.symm)
  have hb3_ne2 : b₃ ≠ b₂ := fun h => hj' (by have := congrFun h j; simpa [b₃, hij.symm] using this)
  have hb3_ext : cubeCorner b₃ ∈ (unitCube n).extremePoints ℝ := (unitCube_extremePoints_eq n).symm ▸ Set.mem_range_self b₃
  obtain ⟨a, c, ha, hc, hac, hcomb⟩ := hb3_seg
  have ha_pos : 0 < a := lt_of_le_of_ne ha (fun h0 => by
    rw [← h0, zero_add] at hac; rw [← h0, hac, zero_smul, one_smul, zero_add] at hcomb
    exact hb3_ne2 (cubeCorner_injective n hcomb.symm))
  have hc_pos : 0 < c := lt_of_le_of_ne hc (fun h0 => by
    rw [← h0, add_zero] at hac; rw [← h0, hac, zero_smul, one_smul, add_zero] at hcomb
    exact hb3_ne1 (cubeCorner_injective n hcomb.symm))
  have heq1 := hb3_ext.2 (cubeCorner_mem_unitCube b₁) (cubeCorner_mem_unitCube b₂) ⟨a, c, ha_pos, hc_pos, hac, hcomb⟩
  exact hb3_ne1 (cubeCorner_injective n heq1.symm)

private lemma corner_face (v w : Word n) (i : Fin n) (hi : v i ≠ w i)
    (he : ∀ j, j ≠ i → v j = w j) (x : Euc n) :
    x ∈ segment ℝ (cubeCorner v) (cubeCorner w) ↔
    x ∈ unitCube n ∧ ∀ j, j ≠ i → x j = cubeCorner v j := by
  constructor
  · intro hx
    have hQ := (witness_unitCube_isConvexBody n).1
    refine ⟨hQ.convex.segment_subset (cubeCorner_mem_unitCube _) (cubeCorner_mem_unitCube _) hx,?_⟩
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hx
    intro j hj
    change a * cubeCorner v j + b * cubeCorner w j = cubeCorner v j
    rw [show cubeCorner w j = cubeCorner v j by simp [cubeCorner,he j hj],← add_mul,hab,one_mul]
  rintro ⟨hx,hj⟩
  let t := if v i then x i else 1-x i
  have ht : t ∈ Icc (0:ℝ) 1 := by
    unfold t
    split <;> constructor <;> linarith [(hx i).1,(hx i).2]
  refine ⟨t,1-t,ht.1,sub_nonneg.mpr ht.2,by ring,?_⟩
  ext j
  change t * cubeCorner v j + (1-t)*cubeCorner w j = x j
  by_cases hji : j = i
  · subst j
    cases hv : v i <;> cases hw : w i <;>
      simp [cubeCorner,t,hv,hw] at hi ⊢
  · rw [show cubeCorner w j = cubeCorner v j by simp [cubeCorner,he j hji],hj j hji]; ring

theorem cube_edge_iff (v w : Word n) :
    edgeSegment (unitCube n) (cubeCorner v) (cubeCorner w) ↔ hammingDist v w = 1 := by
  refine ⟨cube_edge_one v w,?_⟩
  intro hh
  unfold hammingDist at hh
  rw [Finset.card_eq_one] at hh
  simp only [Finset.ext_iff,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] at hh
  obtain ⟨i,hi⟩ := hh
  have hv := (hi i).mpr rfl
  have he (j) (hj : j ≠ i) : v j = w j := not_not.mp (mt (hi j).mp hj)
  let a : Coords n := fun j => if j = i then 0 else if v j then 1 else -1
  have hup (x : Euc n) (hx : x ∈ unitCube n) (j : Fin n) :
      a j * x j ≤ a j * cubeCorner v j := by
    by_cases hj : j = i
    · simp [a,hj]
    cases h : v j <;> simp [a,hj,h,cubeCorner] <;> linarith [(hx j).1,(hx j).2]
  refine ⟨fun h => hv (congrFun (cubeCorner_injective n h) i),form a,?_⟩
  ext x
  rw [corner_face v w i hv he]
  constructor
  · rintro ⟨hx,hf⟩
    refine ⟨hx,fun j hj => ?_⟩
    by_contra hn
    have ht : a j * x j < a j * cubeCorner v j := by
      apply lt_of_le_of_ne (hup x hx j)
      exact fun h => hn (mul_left_cancel₀ (show a j ≠ 0 by
        cases h' : v j <;> simp [a,hj,h']) h)
    exact (hf _ (cubeCorner_mem_unitCube v)).not_gt
      (Finset.sum_lt_sum (fun l _ => hup x hx l) ⟨j,Finset.mem_univ j,ht⟩)
  · rintro ⟨hx,hj⟩
    refine ⟨hx,fun y hy => ?_⟩
    rw [form_apply,form_apply]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : j = i
    · simp [a,h]
    rw [hj j h]
    exact hup y hy j

end NearCube
