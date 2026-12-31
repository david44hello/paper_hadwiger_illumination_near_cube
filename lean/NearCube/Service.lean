-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SupportCoords
public import NearCube.FrameLight
public import NearCube.FrameLightsCount

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)}

/-- A failed light gives a supporting form in coordinates. -/
theorem fail_form (hK : IsConvexBody K) {x v : Euc n}
    (hx : x ∈ frontier K) (hv : v ≠ 0) (hf : ¬ Illuminates K v x) :
    ∃ u : Coords n, u ≠ 0 ∧ (∀ y ∈ K, form u y ≤ form u x) ∧ 0 ≤ form u v := by
  let all : Word n := fun _ => true
  let m : Coords n := fun i => -v i
  have e : inward all m = v := by
    ext i
    change -((if all i then (1:ℝ) else -1) * m i) = v i
    simp [all, m]
  obtain ⟨u, hne, hs, ha⟩ := missed_functional hK hx (w := all) (m := m)
    (by rw [e]; exact hv) (by rw [e]; exact hf)
  refine ⟨u,hne,?_,?_⟩
  · intro y hy
    apply sub_nonpos.mp
    rw [form_apply,form_apply,← Finset.sum_sub_distrib]
    refine le_trans (le_of_eq ?_) (hs y hy)
    apply Finset.sum_congr rfl
    intro i _
    change u i * y i - u i * x i = ((1 - (1:ℝ) * x i) - (1 - 1 * y i))*u i
    ring
  · rw [form_apply]
    simpa only [m, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_nonpos, mul_comm] using ha

theorem small_loss_serves (hn : 1 ≤ n) (hK : IsConvexBody K)
    (ho : K ⊆ unitCube n) {b : ℕ} (hs : smallLoss K b) : serves K b := by
  intro δ hd hd' x hx v hv w J hJ hw
  have hne : light w J δ ≠ 0 := by
    intro he
    let i : Fin n := ⟨0,hn⟩
    have he' := congrArg (fun y : Euc n => y i) he
    change (if w i then (-1:ℝ) else 1) * (if i ∈ J then δ else 1) = 0 at he'
    split_ifs at he' <;> linarith
  by_contra hf
  obtain ⟨u,hu,hux,hbad⟩ := fail_form hK hx hne hf
  exact (not_lt_of_ge hbad) (frame_pairing hd hd' (ho (hK.frontier_subset hx)) hv hw hu
    (fun hl => hs x hx u hu hux hl J hJ))

theorem frame_service (hn : 1 ≤ n) (h : IsConvexBody K) (ho : K ⊆ unitCube n)
    {b : ℕ} (hs : smallLoss K b) {A : Finset (Word n)} (hm : A ⊆ absent K)
    (ha : separated 2 A) (hj : ∀ w ∉ A, (flipsInto w A).card ≤ b) :
    illuminationNumber K + A.card ≤ 2^n :=
  service_saving hn h ho (small_loss_serves hn h ho hs) hm ha hj

end NearCube
