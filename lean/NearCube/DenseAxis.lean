-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Enclosure

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {u : Coords n} {b : ℝ}

private theorem rich_side (hk : rich K) (h : onSigns u b K) (i : Fin n) :
    |u i| + 0.60 * offNorm i u + b ≤ 1 := by
  let v : Coords n := Function.update u i 0
  obtain ⟨w,hw,hl⟩ := hk i v (by simp [v])
  obtain ⟨hp,hi,hm⟩ := pair_mem hw
  have hmem (z : Word n) (hz : z ∈ (omissions K)ᶜ) : signedVertex z ∈ K := by
    simpa [omissions] using hz
  have hn : offNorm i v = offNorm i u := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [v,(Finset.mem_erase.mp hj).1]
  have hf (x : Euc n) : form u x = u i * x i + form v x := by
    rw [form_apply,form_apply,← Finset.add_sum_erase _ (fun j => u j * x j)
      (Finset.mem_univ i), ← Finset.add_sum_erase _ (fun j => v j * x j)
      (Finset.mem_univ i),show v i = 0 by simp [v],zero_mul,zero_add]
    exact congrArg _ (Finset.sum_congr rfl fun j hj => by
      simp [v,(Finset.mem_erase.mp hj).1])
  have hs : form v (signedVertex (flipAt w i)) = form v (signedVertex w) := by
    rw [form_apply,form_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · simp [v,hj]
    · simp [signedVertex,flipAt,hj]
  rw [hn] at hl
  by_cases hu : 0 ≤ u i
  · have ht := (abs_le.mp (h _ (hmem w hp))).2
    rw [hf,show signedVertex w i = 1 by simp [signedVertex,hi]] at ht
    rw [abs_of_nonneg hu]
    linarith
  · have ht := (abs_le.mp (h _ (hmem _ hm))).2
    rw [hf,hs,show signedVertex (flipAt w i) i = -1 by simp [signedVertex,flipAt,hi]] at ht
    rw [abs_of_neg (not_le.mp hu)]
    linarith

theorem dense_axis (hn : 1 ≤ n) (hk : rich K) (h : onSigns u b K) :
    (∑ i, (u i)^2) ≤ 1 ∧ ((∑ i, (u i)^2) = 1 → axisRow u ∧ b = 0) := by
  have hn' : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => |u j|) hn'
  have hneg : onSigns (-u) (-b) K := by
    intro w hw
    simp only [form_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ← neg_add, abs_neg]
    exact h w hw
  have h1 := rich_side hk h i
  have h2 := rich_side hk hneg i
  simp only [Pi.neg_apply,abs_neg,offNorm] at h2
  change |u i| + 0.60 * offNorm i u + -b ≤ 1 at h2
  have ht : 0 ≤ offNorm i u := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hi' : |u i| ≤ 1 := by linarith
  have hr : (∑ j, (u j)^2) ≤ |u i| * (|u i| + offNorm i u) := by
    rw [offNorm, Finset.add_sum_erase _ (fun j => |u j|) (Finset.mem_univ i),Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← sq_abs,pow_two]
    exact mul_le_mul_of_nonneg_right (hi j hj) (abs_nonneg _)
  have hv := mul_le_mul_of_nonneg_left
    (show |u i| + 0.60 * offNorm i u ≤ 1 by linarith) (abs_nonneg (u i))
  have hw : (∑ j, (u j)^2) ≤ 1 - (1 - |u i|)/3 := by
    nlinarith [sq_nonneg (1 - |u i|)]
  refine ⟨by linarith,fun he => ?_⟩
  have ha : |u i| = 1 := by linarith
  refine ⟨⟨i,ha,fun j hj => ?_⟩,by linarith⟩
  have hb : |u j| ≤ offNorm i u :=
    Finset.single_le_sum (f := fun l => |u l|) (fun l _ => abs_nonneg _)
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
  exact abs_eq_zero.mp (by linarith [abs_nonneg (u j)])

end NearCube
