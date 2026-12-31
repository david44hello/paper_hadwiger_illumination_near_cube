-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FlatLights
public import NearCube.FlatHull

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S A T : Finset (Word m)} {r : Word m → Coords m}
  {v w u : Word m} {i j : Fin m} {x z d : Euc m} {t : ℝ} {a : Coords m}

abbrev CutPool (m : ℕ) := Finset (Word m × Coords m)

def pooled (V : CutPool m) (v : Word m) : Prop := v ∈ V.image Prod.fst

def poolPositive (V : CutPool m) : Prop := ∀ p ∈ V, ∀ j, 0 < p.2 j

def poolServes (S : Finset (Word m)) (r : Word m → Coords m) (V : CutPool m) : Prop :=
  ∀ v i, ∃ p ∈ V, Illuminates (cutBody S r) (inwardAt p.1 p.2) (cutTip S r v i)

def supplies (V : CutPool m) (r : Word m → Coords m) (v : Word m) (i : Fin m) : Prop :=
  ∃ a, (v,a) ∈ V ∧ cutRow r v a i

def hasCorner (V : CutPool m) (S : Finset (Word m)) (r : Word m → Coords m) (v : Word m) : Prop :=
  ∃ a, (v,a) ∈ V ∧ ∀ i, flipAt v i ∈ S → r (flipAt v i) i = 1 → cutRow r v a i

def poolDoubles (V : CutPool m) : Finset (Word m) :=
  Finset.univ.filter fun v => ∃ a b, (v,a) ∈ V ∧ (v,b) ∈ V ∧ a ≠ b

def coversPenalty (S : Finset (Word m)) (r : Word m → Coords m)
    (A E : Finset (Word m)) : Prop :=
  cutForced S r A ⊆ E ∧ ∀ e ∈ cutPairs S r A, ∃ v ∈ e, v ∈ E

theorem flip_distinct (v : Word m) (i : Fin m) : flipAt v i ≠ v := by
  intro he
  have h := congrFun he i
  cases h' : v i <;> simp [flipAt,h'] at h

theorem cut_touch_flip (h : cutTouch S r v i) : cutTouch S r (flipAt v i) i := by
  rw [cutTouch,flip_twice,add_comm]
  exact ⟨h.2.1,h.1,h.2.2⟩

theorem cut_touch_same (h : cutTouch S r v i) :
    cutTip S r v i = cutTip S r (flipAt v i) i := by
  rw [cutTip,cutTip,if_pos h.1,if_pos h.2.1,cut_flip,
    show 1 - r v i = r (flipAt v i) i by linarith [h.2.2]]

theorem cut_one (h : v ∈ S) (he : r v i = 1) :
    cutTip S r v i = cubeCorner (flipAt v i) := by
  rw [cutTip,if_pos h,he,cut_flip,sub_self,cut_zero]

theorem cut_tip_other (hv : v ∉ S) (r : Word m → Coords m) (i : Fin m) :
    cutTip S r v i = cubeCorner v := by
  rw [cutTip,if_neg hv,cut_zero]

theorem cut_agree {a : Coords m} (ha : ∀ k, 0 < a k)
    (hl : Illuminates (cutBody S r) (inwardAt v a) x) : trialAgrees v x := by
  have h := (trial_agrees (show cutBody S r ⊆ unitCube m from fun _ hx => hx.1) hl).1
  rw [cut_sign ha] at h
  exact h

theorem cut_unique_corner (ha : ∀ k, 0 < a k)
    (hl : Illuminates (cutBody S r) (inwardAt v a) (cubeCorner w)) : v = w := by
  have h := cut_agree ha hl
  funext k
  cases hw : w k
  · exact (h k).1 (by simp [cubeCorner,hw])
  exact (h k).2 (by simp [cubeCorner,hw])

theorem cut_either (ha : ∀ k, 0 < a k)
    (hl : Illuminates (cutBody S r) (inwardAt v a) (cutTip S r w i)) :
    v = w ∨ v = flipAt w i :=
  agrees_on_edge (cut_agree ha hl) fun _ hk => cut_fixed _ _ hk

theorem cut_must (hr : cutRadii S r) (hw : flipAt v i ∈ S)
    (hl : Illuminates (cutBody S r) (inwardAt v a) (cutTip S r (flipAt v i) i)) :
    cutRow r v a i := by
  apply (cut_cross _ _ _ _).mp
  apply cut_strict hr hw i (cut_tip_mem hr _ _) _ hl
  rw [cutTip,if_pos hw,cut_at_point _ _ _ (hr.1 _ hw i).1.le,div_self (hr.1 _ hw i).1.ne']

end NearCube
