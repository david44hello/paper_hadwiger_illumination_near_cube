-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodePerfect
public import NearCube.CodeEdges

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ} {S T P U : Finset (Word m)} {v u w : Word m}
  {i j : Fin m} {c : Bool} {F : Set (Euc m)} {r : Word m → Coords m}
  {x z : Euc m} {a b : Coords m} {δ : ℝ}

theorem odd_involution (hm : Odd m) (f : Fin m → Fin m) (h : ∀ i, f (f i) = i) :
    ∃ i, f i = i := by
  by_contra! hf
  let A := Finset.univ.filter fun i => i < f i
  have he : A.image f = Aᶜ := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      simp [A,h,(Finset.mem_filter.mp hj).2.le]
    intro hi
    have hh : f i ≤ i := by simpa [A] using hi
    exact Finset.mem_image.mpr ⟨f i,by simp [A,h,lt_of_le_of_ne hh (hf i)],h i⟩
  have hh := Finset.card_compl_add_card A
  rw [← he,Finset.card_image_of_injective _ (Function.LeftInverse.injective h),
    Fintype.card_fin] at hh
  obtain ⟨l,hl⟩ := hm
  omega

theorem odd_uncovered (hm : Odd m) (ht : oneNeighbor T) (hv : v ∉ T) :
    ∃ i, flipAt v i ∉ neighborsOf T := by
  by_contra! h
  choose f hf using fun i => in_neighbors.mp (h i)
  have hh (i) : f (f i) = i := by
    have hn : i ≠ f i := by
      intro he
      have hi := hf i
      rw [← he,flip_twice] at hi
      contradiction
    exact ht _ _ _ (hf (f i)) (by rw [flips_commute v hn.symm]; exact hf i)
  obtain ⟨i,hi⟩ := odd_involution hm f hh
  have hh' := hf i
  rw [hi,flip_twice] at hh'
  contradiction

theorem one_count (ht : oneNeighbor T) : (neighborsOf T).card = m*T.card := by
  have he (v) (hv : v ∈ neighborsOf T) : (nearBits v T).card = 1 := by
    obtain ⟨i,hi⟩ := in_neighbors.mp hv
    refine Finset.card_eq_one.mpr ⟨i,?_⟩
    ext j
    rw [mem_nearBits,Finset.mem_singleton]
    exact ⟨fun hj => ht v j i hj hi,fun he => he.symm ▸ hi⟩
  rw [← bits_count T,Finset.sum_congr rfl he]
  simp

theorem neighbors_le (T : Finset (Word m)) : (neighborsOf T).card ≤ m*T.card := by
  rw [← bits_count T]
  have h : (∑ _v ∈ neighborsOf T, 1) ≤ ∑ v ∈ neighborsOf T, (nearBits v T).card := by
    refine Finset.sum_le_sum fun v hv => Finset.card_pos.mpr ?_
    obtain ⟨i,hi⟩ := in_neighbors.mp hv
    exact ⟨i,mem_nearBits.mpr hi⟩
  simpa using h

theorem odd_parity_bound (hm : 3 ≤ m) (ho : Odd m) (ht : oneNeighbor T)
    (hc : T ⊆ colorClass m c) : (m+1)*T.card ≤ 2^(m-1) := by
  let B := colorClass m (!c) \ neighborsOf T
  have hs : colorClass m c \ T ⊆ neighborsOf B := by
    intro v hv
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨i,hi⟩ := odd_uncovered ho ht h2
    exact in_neighbors.mpr ⟨i,Finset.mem_sdiff.mpr ⟨by simp [in_color.mp h1],hi⟩⟩
  have h := (Finset.card_le_card hs).trans (neighbors_le B)
  have hm' : 1 ≤ m := by omega
  have hT := Finset.card_le_card hc
  have hR := Finset.card_le_card (color_neighbors hc)
  rw [color_card hm'] at hT
  rw [one_count ht,color_card hm'] at hR
  unfold B at h
  rw [Finset.card_sdiff_of_subset hc,Finset.card_sdiff_of_subset (color_neighbors hc),
    color_card hm',color_card hm',one_count ht] at h
  have h' : 2^(m-1) ≤ T.card + m * (2^(m-1)-m*T.card) := by omega
  have he : m * (2^(m-1)-m*T.card) + m*(m*T.card) = m*2^(m-1) := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hR]
  refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < m-1)
  rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul]
  have hmul : (m+1)*T.card ≤ m*((m+1)*T.card) := Nat.le_mul_of_pos_left _ (by omega)
  have hmul' : 2^(m-1) ≤ m*(2:ℕ)^(m-1) := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith [Nat.sub_add_cancel hmul,Nat.sub_add_cancel hmul']

end NearCube
