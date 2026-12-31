-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.RobustGrid

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

theorem mesh_endpoint (hN : 0 < N) (b : Bool) :
    meshLevel (N := N) (b,Fin.last N) = 1 := by simp [meshLevel,hN.ne']

theorem mesh_abs_shift {v : Mesh N} {y : ℝ} (he : y = meshSign v.1 * |y|) :
    |y - meshValue v| = abs (|y| - meshLevel v) := by
  conv_lhs => rw [he]
  rw [meshValue,← mul_sub,abs_mul,mesh_sign_abs,one_mul]

theorem first_grid (hN : 0 < N) (hr : 0 < r) (hmesh : (1:ℝ)/N ≤ r/2)
    (hx : x ∈ Q m) (hh : manyBits r x) :
    ∃ Y : Fin m → Mesh N, gridSafe r x Y (activeBits r x) ∧ ∀ i, |x i| ≤ meshLevel (Y i) := by
  obtain ⟨U,hU⟩ := round_mesh hN hx
  let Y := fun i => if i ∈ activeBits r x then U i else meshAtom (U i)
  have hy (i) : x i = meshSign (Y i).1 * |x i| := by
    unfold Y
    split <;> exact (hU i).1
  have he (i) (hi : i ∉ activeBits r x) : meshLevel (Y i) = 1 := by
    rw [show Y i = meshAtom (U i) from ite_eq_right hi]
    exact mesh_endpoint hN _
  have hm (i) : |x i| ≤ meshLevel (Y i) := by
    by_cases hi : i ∈ activeBits r x
    · rw [show Y i = U i from ite_eq_left hi]
      exact (hU i).2.1
    rw [he i hi];simpa using hx i
  refine ⟨Y,⟨?_,?_,?_,hy,fun i => Or.inr (hm i),he⟩,hm⟩
  · unfold manyBits at hh
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · intro i hi
    rw [show Y i = U i from ite_eq_left hi]
    linarith [in_active.mp hi,(hU i).2.2]
  have hc (i) : |x i - meshValue (Y i)| ≤ 2*r := by
    rw [mesh_abs_shift (hy i),abs_of_nonpos (sub_nonpos.mpr (hm i))]
    by_cases hi : i ∈ activeBits r x
    · rw [show Y i = U i from ite_eq_left hi]
      linarith [(hU i).2.2]
    rw [he i hi]
    linarith [lt_of_not_ge (mt in_active.mpr hi)]
  refine (Finset.sum_le_sum (fun i _ => hc i)).trans_eq ?_
  simp [mul_comm]

end NearCube
