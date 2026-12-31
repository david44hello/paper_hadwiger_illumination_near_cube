-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {F : Set (Euc m)} {x z : Euc m} {a b : Coords m} {v w : Word m}
  {i : Fin m} {A : Finset (Word m)}

theorem open_pin (hz : z ∈ unitCube m) (hx : x ∈ unitCube m)
    (he : edgePoint v i x) (ha : ∀ j, 0 < |a j|) (hb : ∀ j, 0 < |b j|)
    (hu : (∑ j, |a j| * edgeGap v z j) ≤ |a i| * edgeGap v x i)
    (ht : (∑ j, |b j| * edgeGap (flipAt v i) z j) ≤
      |b i| * edgeGap (flipAt v i) x i) :
    z = x := by
  have nonneg (y : Word m) (u : Coords m) (k : Fin m) :
      0 ≤ |u k| * edgeGap y z k := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h1 : edgeGap v z i ≤ edgeGap v x i :=
    le_of_mul_le_mul_left ((Finset.single_le_sum
      (fun k _ => nonneg v a k) (Finset.mem_univ i)).trans hu) (ha i)
  have h2 : edgeGap (flipAt v i) z i ≤ edgeGap (flipAt v i) x i :=
    le_of_mul_le_mul_left ((Finset.single_le_sum
      (fun k _ => nonneg (flipAt v i) b k) (Finset.mem_univ i)).trans ht) (hb i)
  have h3 : edgeGap v z i = edgeGap v x i := by
    linarith [gap_flip (v := v) hz i,gap_flip (v := v) hx i]
  ext j
  by_cases hj : j = i
  · subst j
    cases hw : v i <;> simp [edgeGap,cubeCorner,hw,abs_of_nonneg (hz i).1,
      abs_of_nonneg (hx i).1,abs_of_nonpos (sub_nonpos.mpr (hz i).2),
      abs_of_nonpos (sub_nonpos.mpr (hx i).2)] at h3 <;> linarith
  · have h4 := (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({j,i} : Finset (Fin m)))
      (f := fun k => |a k| * edgeGap v z k) (fun k _ _ => nonneg v a k)).trans hu
    simp only [Finset.sum_insert (by simpa using hj : j ∉ ({i} : Finset (Fin m))),
      Finset.sum_singleton,h3] at h4
    have hz' : edgeGap v z j = 0 := by
      apply (show 0 ≤ edgeGap v z j from abs_nonneg _).antisymm' 
      apply le_of_mul_le_mul_left _ (ha j)
      linarith
    rw [he.2 j hj]
    exact sub_eq_zero.mp (abs_eq_zero.mp hz')

end NearCube
