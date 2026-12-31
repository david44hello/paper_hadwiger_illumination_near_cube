-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OppositeFaces
public import NearCube.OppositeProbability

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {f g : Word m → Fin m}

theorem pair_assignment (hk : 31 ≤ k) (hm : m = 3*k) (hd : separated 5 D) :
    ∃ f : Word m → Fin m, ∀ b (H : Finset (Fin m)), H.card = pairBits k → pairHit b H D f := by
  have hm' : 0 < m := by omega
  letI : Nonempty (Fin m) := ⟨⟨0,hm'⟩⟩
  let bad := fun p : Word m × Finset (Fin m) => pairFail p.1 p.2 D
  let N := Fintype.card (Word m → Fin m)
  let r := (m:ℝ)*(6/5)
  have hp : (0:ℝ) < N := by exact_mod_cast Fintype.card_pos
  have h1 : ((pairFaces m k).card:ℝ) < Real.exp r :=
    lt_of_le_of_lt (by exact_mod_cast pair_face_count m k : ((pairFaces m k).card:ℝ) ≤ (3:ℝ)^m)
      (face_cover_bound hm')
  have h2 : (((pairFaces m k).biUnion bad).card:ℝ) < N := by
    calc
      _ ≤ ∑ p ∈ pairFaces m k, ((bad p).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairFaces m k, (N:ℝ) * Real.exp (-r) :=
        Finset.sum_le_sum fun p hp =>
          pair_failure hk hm (Finset.mem_filter.mp hp).2.1 hd _
      _ < Real.exp r * (N * Real.exp (-r)) := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_lt_mul_of_pos_right h1 (by positivity)
      _ = N := by rw [mul_left_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  have hn : ¬ Finset.univ ⊆ (pairFaces m k).biUnion bad := by
    intro hs
    have he := Finset.card_le_card hs
    rw [Finset.card_univ] at he
    exact h2.not_ge (by exact_mod_cast he)
  obtain ⟨f,_,h⟩ := Finset.not_subset.mp hn
  refine ⟨f,?_⟩
  intro b H hh
  obtain ⟨v,hv,he⟩ := normalize_face b hh
  have hc : pairHit v H D f := by
    by_contra hneg
    exact h (Finset.mem_biUnion.mpr ⟨(v,H),hv,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hneg⟩⟩)
  simpa only [pairHit,pairSet,he] using hc

end NearCube
