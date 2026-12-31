-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.LocalData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {w v : Word n} {i j : Fin n} {x y p : Euc n}
  {r a A h δ γ η C q β B g : ℝ}

private lemma local_order_step {u v : Fin n → ℝ}
    (hu : ∀ l, u l < r) (hv : ∀ l, v l < r) (hi : v i < u i) :
    ∃ T : ℝ, 0 ≤ T ∧
      (∀ l, u l + T * (u l - v l) ≤ r) ∧
      (∀ l, v l + T * (v l - u l) ≤ r) ∧
      ∃ j, u j + T * (u j - v j) = r ∨
        v j + T * (v j - u j) = r := by
  let f : Fin n → ℝ := fun l =>
    max ((u l - v l) / (r - u l)) ((v l - u l) / (r - v l))
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin n)) f ⟨i, Finset.mem_univ i⟩
  have hleft (l : Fin n) : (u l - v l) / (r - u l) ≤ f j := by
    exact le_trans (le_max_left _ _) (hj l (Finset.mem_univ l))
  have hright (l : Fin n) : (v l - u l) / (r - v l) ≤ f j := by
    exact le_trans (le_max_right _ _) (hj l (Finset.mem_univ l))
  have hM : 0 < f j :=
    lt_of_lt_of_le (div_pos (sub_pos.mpr hi) (sub_pos.mpr (hu i))) (hleft i)
  have hle (s t : ℝ) (hs : s < r) (hst : (s - t) / (r - s) ≤ f j) :
      s + (f j)⁻¹ * (s - t) ≤ r := by
    have hb := (div_le_iff₀ (sub_pos.mpr hs)).mp hst
    have hc := mul_le_mul_of_nonneg_left hb (inv_pos.mpr hM).le
    rw [← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul] at hc
    linarith only [hc]
  have heq (s t : ℝ) (hs : s < r) (hst : (s - t) / (r - s) = f j) :
      s + (f j)⁻¹ * (s - t) = r := by
    have hb := (div_eq_iff (sub_pos.mpr hs).ne').mp hst
    rw [hb, ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]
    ring
  refine ⟨(f j)⁻¹, (inv_pos.mpr hM).le, ?_, ?_, j, ?_⟩
  · intro l
    exact hle (u l) (v l) (hu l) (hleft l)
  · intro l
    exact hle (v l) (u l) (hv l) (hright l)
  · have hchoice :
        f j = (u j - v j) / (r - u j) ∨
        f j = (v j - u j) / (r - v j) := by
      exact max_choice _ _
    rcases hchoice with h | h
    · exact Or.inl (heq (u j) (v j) (hu j) h.symm)
    · exact Or.inr (heq (v j) (u j) (hv j) h.symm)

private lemma local_order_lower {s t T : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hsr : s < r)
    (hb : t + T * (t - s) ≤ r) :
    -r < s + T * (s - t) := by
  by_cases heq : s = t
  · rw [heq, sub_self, mul_zero, add_zero]
    linarith only [hs, hsr, heq]
  · have hpos : 0 < s + t := by
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · linarith only [hs, hlt]
      · linarith only [ht, hgt]
    have hsum : s + T * (s - t) + (t + T * (t - s)) = s + t := by
      ring
    linarith only [hsum, hpos, hb]

theorem local_order (ho : K ⊆ Q n) (hp : strongLocal K w p r A γ)
    (hx : x ∈ K) (hA : 0 ≤ A) (hA' : A < r) (hd : 0 < δ)
    (he : ∀ j, j ≠ i → depth w x j < r ∧ guardStep K w x i j r A δ) :
    depth w p i ≤ depth w x i := by
  apply le_of_not_gt
  intro hi
  have hp0 (l : Fin n) : 0 ≤ depth w p l :=
    (depth_in_cube ho hp.1.1 w l).1
  have hx0 (l : Fin n) : 0 ≤ depth w x l :=
    (depth_in_cube ho hx w l).1
  have hpr : ∀ l, depth w p l < r := hp.1.2.1
  have hxr : ∀ l, depth w x l < r := by
    intro l
    by_cases hli : l = i
    · subst l
      exact lt_trans hi (hpr i)
    · exact (he l hli).1
  obtain ⟨T, hT, hpu, hxu, j, hj⟩ :=
    local_order_step (u := depth w p) (v := depth w x) hpr hxr hi
  have hpl (l : Fin n) :
      -r < depth w p l + T * (depth w p l - depth w x l) :=
    local_order_lower (hp0 l) (hx0 l) (hpr l) (hxu l)
  have hxl (l : Fin n) :
      -r < depth w x l + T * (depth w x l - depth w p l) :=
    local_order_lower (hx0 l) (hp0 l) (hxr l) (hpu l)
  have hps (k : Fin n) :
      depth w p k + T * (depth w p k - depth w x k) < r - A := by
    apply lt_of_not_ge
    intro hk
    refine (hp.2 k).2 x hx T hT hk (hpu k) ?_
    intro l hl
    simpa only [ite_eq_right hl, zero_sub, zero_add] using And.intro (hpl l) (hpu l)
  have hjx : depth w x j + T * (depth w x j - depth w p j) = r := by
    rcases hj with hjp | hjx
    · linarith only [hps j, hjp, hA]
    · exact hjx
  have hji : j ≠ i := by
    intro h
    subst j
    have hneg := mul_nonpos_of_nonneg_of_nonpos hT (sub_nonpos.mpr hi.le)
    linarith only [hneg, hjx, hxr i]
  refine (he j hji).2 p hp.1.1 T hT ?_ hjx.le ?_
  · linarith only [hjx, hd]
  · intro l hl
    by_cases hli : l = i
    · subst l
      simp only [eq_self, ite_true]
      have hsum :
          depth w x i + T * (depth w x i - depth w p i) +
            (depth w p i + T * (depth w p i - depth w x i)) =
          depth w x i + depth w p i := by
        ring
      constructor
      · linarith only [hsum, hps i, hx0 i, hp0 i]
      · linarith only [hxu i, hA]
    · simpa only [ite_eq_right hli, zero_sub, zero_add] using And.intro (hxl l) (hxu l)

end NearCube
