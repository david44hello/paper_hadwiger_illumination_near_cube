-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.RobustCore
public import NearCube.ClipEntry
public import NearCube.RobustGrid
public import NearCube.FairTarget

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

theorem clip_cost (hN : 0 < N) (hr : 0 < r) (hu : r ≤ 1/2)
    (hy : gridSafe r x Y H) (hv : fairHit a Y V) :
    ∑ i, |x i - (1-r)*clipValue r (V i)| ≤ (a+4*r)*m := by
  have he (i) : |x i - (1-r)*clipValue r (V i)| ≤
      |x i - meshValue (Y i)| + cellError (Y i) (V i) + 2*r := by
    unfold cellError
    linarith [abs_sub_le (x i) (cellValue (V i)) ((1-r)*clipValue r (V i)),
      abs_sub_le (x i) (meshValue (Y i)) (cellValue (V i)),clip_move hN hr (by linarith) (V i)]
  apply (Finset.sum_le_sum fun i _ => he i).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have ht := hv.2
  unfold meshCost at ht
  linarith [hy.2.2.1]

theorem clip_box (hN : 0 < N) (hr : 0 < r) (hu : r ≤ 0.005)
    (ha : a+10*r ≤ α) (ha' : α ≤ 1) (hd0 : 0 ≤ δ) (hd : δ ≤ r^2/4)
    (hx : x ∈ Q m) (hy : gridSafe r x Y H) (hv : fairHit a Y V) :
    box (x - (1-r) • clipped r V) (r^2/4) ⊆ scaledCore m α δ := by
  have hp : r^2/4 ≤ r := by nlinarith
  apply core_box (by linarith : δ < 1)
  · intro i
    have hi : |x i| ≤ 1 := by simpa using hx i
    have hh : 1-r < |x i| → meshLevel (Y i) = 1 := fun h =>
      hy.2.2.2.2.2 i (fun h1 => h.not_ge (in_active.mp h1))
    have he := clip_entry hN hr (by linarith) ⟨abs_nonneg (x i),hi⟩ (hy.2.2.2.2.1 i)
      hh (hv.1 i)
    rw [← hy.2.2.2.1 i] at he
    change |x i - (1-r)*clipValue r (V i)| + _ ≤ _
    linarith
  have hh : a + 4*r + r^2/4 ≤ (1-δ)*α := by nlinarith
  change (∑ i, |x i - (1-r)*clipValue r (V i)|) + _ ≤ _
  linarith [clip_cost hN hr (by linarith) hy hv,
    mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) m)]

end NearCube
