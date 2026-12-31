-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TransitionLayer
public import NearCube.FrameData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n m k : ℕ} {A B C D S T X Y : Finset (Word n)}
  {u v w c : Word n} {i j : Fin n} {K : Set (Euc n)}

variable {x : Euc n} {b : ℕ} {δ : ℝ}

def exceptionZone (c : Word n) (B : Finset (Word n)) : Set (Euc n) :=
  {x | x = cubeCorner c ∨ ∃ i, flipAt c i ∈ B ∧ ∀ j, j ≠ i → x j = cubeCorner c j}

theorem zone_closed (c : Word n) (B : Finset (Word n)) : IsClosed (exceptionZone c B) := by
  simp only [exceptionZone,Set.setOf_or,Set.setOf_exists,Set.setOf_and,Set.setOf_forall]
  apply IsClosed.union (isClosed_eq continuous_id continuous_const)
  apply isClosed_iUnion_of_finite
  intro i
  apply IsClosed.inter
  · by_cases h : flipAt c i ∈ B <;> simp [h]
  refine isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
  fun_prop

def regularTarget (A : Finset (Word n)) (v : Word n) (x : Euc n) (δ : ℝ) : Prop :=
  ∃ w ∉ A, ∀ i, v i ≠ w i → i ∈ flipsInto w A ∧ δ/2 < |x i - cubeCorner v i|

theorem one_target (hv : v ∈ A) (hw : flipAt v i ∉ A)
    (hx : x i ≠ cubeCorner v i) : regularTarget A v x 0 := by
  refine ⟨flipAt v i,hw,fun j hj => ?_⟩
  have he : j = i := by by_contra hn; exact hj (by simp [flipAt,hn])
  subst j
  exact ⟨by simp [flipsInto,flip_twice,hv],by rw [zero_div]; exact abs_pos.mpr (sub_ne_zero.mpr hx)⟩

theorem two_target (hi : flipAt c i ∈ B) (hj : flipAt c j ∈ B) (hne : i ≠ j)
    (hx : x i ≠ cubeCorner c i) (hy : x j ≠ cubeCorner c j) (hb : separated 2 B) :
    regularTarget (insert c B) c x 0 := by
  let w := flipAt (flipAt c i) j
  have hw : w ∉ insert c B := by
    rw [Finset.mem_insert]
    intro h
    have he := h.resolve_right (independent_flip hb hi j)
    have hh : hammingDist w c = 2 := flip_second c hne
    rw [he,hammingDist_self] at hh
    omega
  refine ⟨w,hw,fun l hl => ?_⟩
  by_cases h : l = j
  · subst l
    exact ⟨by simp [w,flipsInto,flip_twice,hi],
      by rw [zero_div]; exact abs_pos.mpr (sub_ne_zero.mpr hy)⟩
  have hl' : l = i := by by_contra h'; exact hl (by simp [w,flipAt,h,h'])
  subst l
  have he : flipAt w i = flipAt c j := by rw [show w = _ from flips_commute c hne,flip_twice]
  exact ⟨by simp [flipsInto,he,hj],by rw [zero_div]; exact abs_pos.mpr (sub_ne_zero.mpr hx)⟩

theorem zone_route (hs : B ⊆ absent K) (hb : separated 2 B) (hx : x ∈ K)
    (hz : x ∉ exceptionZone c B) (v : Word n) : regularTarget (insert c B) v x 0 := by
  have hd {w : Word n} (hw : x ≠ cubeCorner w) : ∃ i, x i ≠ cubeCorner w i := by
    by_contra! he
    exact hw (by ext i; exact he i)
  by_cases he : v = c
  · subst v
    obtain ⟨i,hi⟩ := hd (w := c) (fun h => hz (Or.inl h))
    have hall (j) (hj : x j ≠ cubeCorner c j) : flipAt c j ∈ B ∨ regularTarget (insert c B) c x 0 := by
      by_cases hu : flipAt c j ∈ B
      · exact Or.inl hu
      exact Or.inr (one_target (Finset.mem_insert_self c B)
        (by simp [hu,flip_distinct]) hj)
    rcases hall i hi with h|h
    · have ht : ¬∀ j, j ≠ i → x j = cubeCorner c j := fun ht => hz (Or.inr ⟨i,h,ht⟩)
      push Not at ht
      obtain ⟨j,hj,hj'⟩ := ht
      rcases hall j hj' with hp|hp
      · exact two_target h hp hj.symm hi hj' hb
      exact hp
    exact h
  by_cases hv : v ∈ B
  · have hm : x ≠ cubeCorner v := by
      intro he
      exact (Finset.mem_filter.mp (hs hv)).2 (he ▸ hx)
    obtain ⟨i,hi⟩ := hd hm
    have ht (j) (hj : x j ≠ cubeCorner v j) (hne : flipAt v j ≠ c) :
        regularTarget (insert c B) v x 0 :=
      one_target (Finset.mem_insert_of_mem hv)
        (by simp [hne,independent_flip hb hv j]) hj
    by_cases hu : flipAt v i = c
    · have h1 : flipAt c i = v := by rw [← hu,flip_twice]
      have h2 : ¬∀ j, j ≠ i → x j = cubeCorner c j := fun hh =>
        hz (Or.inr ⟨i,by rwa [h1],hh⟩)
      push Not at h2
      obtain ⟨j,hj,hj'⟩ := h2
      apply ht j
      · simpa [cubeCorner,← hu,flipAt,hj] using hj'
      exact fun heq => hj (flip_bit_inj v (heq.trans hu.symm))
    exact ht i hi hu
  exact ⟨v,by simp [he,hv],fun _ h => (h rfl).elim⟩

end NearCube
