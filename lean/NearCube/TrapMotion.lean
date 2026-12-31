-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PatchData
public import NearCube.RowMass
public import NearCube.MassBudget

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K X : Set (Euc n)} {w : Word n} {i j : Fin n}
  {G : Finset (Word n)} {p : Word n → Euc n} {γ β η q : ℝ} {f : Coords n}

private lemma motion_form_le {x y : Euc n} {d : ℝ}
    (hfi : f i = 1) (hf : offNorm i f ≤ q)
    (hd : 0 ≤ d) (hgap : q * d ≤ y i - x i)
    (hdist : ∀ l, l ≠ i → |x l - y l| ≤ d) :
    form f x ≤ form f y := by
  have hsum :
      (∑ l ∈ Finset.univ.erase i, f l * (x l - y l)) ≤ offNorm i f * d := by
    unfold offNorm
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro l hl
    calc
      f l * (x l - y l) ≤ |f l * (x l - y l)| := le_abs_self _
      _ = |f l| * |x l - y l| := abs_mul _ _
      _ ≤ |f l| * d :=
        mul_le_mul_of_nonneg_left (hdist l (Finset.mem_erase.mp hl).1) (abs_nonneg _)
  have htotal : (∑ l, f l * (x l - y l)) ≤ 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hfi, one_mul]
    linarith only [hsum, mul_le_mul_of_nonneg_right hf hd, hgap]
  rw [form_apply, form_apply, ← sub_nonpos, ← Finset.sum_sub_distrib]
  simpa only [mul_sub] using htotal

private lemma motion_dist (w : Word n) {x y : Euc n} {l : Fin n}
    (hx : 0 ≤ depth w x l ∧ depth w x l ≤ η)
    (hy : 0 ≤ depth w y l ∧ depth w y l ≤ η) :
    |x l - y l| ≤ η := by
  have h := reflected_abs w (x - y) l
  change |signedVertex w l * (x l - y l)| = |x l - y l| at h
  rw [← h, mul_sub]
  unfold depth reflectAt at hx hy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem trap_motion (ho : K ⊆ Q n) (hp : nearPoints K G p γ) (hw : w ∈ pairs G i)
    (hX : X ⊆ K) {C : ℝ}
    (hq : 0 ≤ q) (hc : 0 ≤ C) (hγ : γ ≤ η) (he : q * η ≤ 1 - γ)
    (hqc : q*C ≤ 1)
    (hm : ∀ x ∈ X, ∃ v, (v = w ∨ v = flipAt w i) ∧ orthant v x ∧
      depth v (p v) i ≤ depth v x i ∧
      ∀ l, l ≠ i → |x l - p v l| ≤ C * (depth v x i - depth v (p v) i) ∧
        depth v x l ≤ η) : trapped X p i w η q := by
  obtain ⟨hwG, hwi, hfG⟩ := pair_mem hw
  have hout : ∀ x ∈ X, ∀ l, l ≠ i → 0 ≤ depth w x l ∧ depth w x l ≤ η := by
    intro x hx l hl
    refine ⟨(depth_in_cube ho (hX hx) w l).1, ?_⟩
    obtain ⟨v, hv, _, _, hdist⟩ := hm x hx
    have h := (hdist l hl).2
    rcases hv with hv | hv
    · rw [hv] at h
      exact h
    · rw [hv, equal_depth hl] at h
      exact h
  have hpout : ∀ v ∈ G, ∀ l, 0 ≤ depth v (p v) l ∧ depth v (p v) l ≤ η := by
    intro v hv l
    exact ⟨(depth_in_cube ho (hp v hv).1 v l).1, ((hp v hv).2 l).trans hγ⟩
  have hη : 0 ≤ η := (hpout w hwG i).1.trans (hpout w hwG i).2
  have hs : signedVertex w i = 1 := by
    change (if w i then (1 : ℝ) else -1) = 1
    simp [hwi]
  have hplus : ∀ y : Euc n, depth w y i = 1 - y i := by
    intro y
    simp only [depth, reflectAt, hs, one_mul]
  have hminus : ∀ y : Euc n, depth (flipAt w i) y i = 1 + y i := by
    intro y
    linarith only [opposite_depth w y i, hplus y]
  refine ⟨hout, ?_⟩
  intro f hfi hf x hx
  obtain ⟨v, hv, horth, hnear, hdist⟩ := hm x hx
  have hsign : depth v x i ≤ 1 := sub_le_self _ (horth i)
  have hnon : 0 ≤ C * (depth v x i - depth v (p v) i) :=
    mul_nonneg hc (sub_nonneg.mpr hnear)
  have hcost : q * (C * (depth v x i - depth v (p v) i)) ≤
      depth v x i - depth v (p v) i := by
    rw [← mul_assoc]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hqc (sub_nonneg.mpr hnear)
  rcases hv with hv | hv <;> subst v
  · constructor
    · refine motion_form_le hfi hf hη ?_ ?_
      · apply he.trans
        linarith only [hsign, (hp (flipAt w i) hfG).2 i, hplus x,
          hminus (p (flipAt w i))]
      · intro l hl
        apply motion_dist w
        · rw [← equal_depth hl w (p (flipAt w i))]
          exact hpout (flipAt w i) hfG l
        · exact hout x hx l hl
    · refine motion_form_le hfi hf hnon ?_ ?_
      · apply hcost.trans
        linarith only [hplus x, hplus (p w)]
      · intro l hl
        exact (hdist l hl).1
  · constructor
    · refine motion_form_le hfi hf hnon ?_ ?_
      · apply hcost.trans
        linarith only [hminus x, hminus (p (flipAt w i))]
      · intro l hl
        rw [abs_sub_comm]
        exact (hdist l hl).1
    · refine motion_form_le hfi hf hη ?_ ?_
      · apply he.trans
        linarith only [hsign, (hp w hwG).2 i, hminus x, hplus (p w)]
      · intro l hl
        exact motion_dist w (hout x hx l hl) (hpout w hwG l)

end NearCube
