-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeLoss
public import NearCube.CodeVolume
public import NearCube.FlatHull

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m h a q k : ℕ} {S T U C : Finset (Word m)} {F : Set (Euc m)} {c : Bool}

theorem prescribed_example (hm : 3 ≤ m) (S T : Finset (Word m)) :
    flatExample (cutBody S (prescribedRadii T)) := by
  have hr := prescribed_cuts hm S T
  refine ⟨⟨cut_body hm hr,fun _ hx => hx.1,?_⟩,fun v i t ht => prescribed_contacts hm S T v i ht,
    cut_polytope (by omega) hr, prescribedRadii T, by rw [cut_absent hr]; exact hr,
    by rw [cut_absent hr]⟩
  intro v i
  exact ⟨cutPoint v i (1/2),prescribed_contacts hm S T v i (by constructor <;> norm_num),
    cut_on_edge v i (by constructor <;> norm_num)⟩

theorem joint_example (hm : 3 ≤ m) (ha : a ≤ 2^(m-1)) (hh : a ≤ h) (hh' : h ≤ 2*a)
    (hq : q ≤ codeSize (m-1)) (hs : q ≤ a / m) :
    ∃ F : Set (Euc m), flatExample F ∧ (absent F).card = h ∧
      maxSeparated 2 (absent F) = a ∧ illuminationNumber F + a = 2^m + q := by
  cases m with
  | zero => omega
  | succ n =>
    rw [Nat.succ_sub_one] at ha hq
    obtain ⟨C,U,hc,hC,hU,hu⟩ := select_balls ha hq hs
    obtain ⟨E,hE,he⟩ := Finset.exists_subset_card_eq (show h-a ≤ U.card by omega)
    let S := pairLifts U E
    let T := markedLifts C S
    refine ⟨_,prescribed_example hm S T,?_⟩
    rw [cut_absent (prescribed_cuts hm S T)]
    refine ⟨?_,(pair_lifts_max hE).trans hU,?_⟩
    · rw [show S = pairLifts U E from rfl,pair_lifts_card]
      omega
    simpa only [hU,hC] using joint_value hm hc hu hE

theorem lower_code (hm : 3 ≤ m) (ha : a ≤ 2^(m-1)) (hh : a ≤ h) (hh' : h ≤ 2*a) :
    ∃ F : Set (Euc m), flatExample F ∧ (absent F).card = h ∧
      maxSeparated 2 (absent F) = a ∧
      illuminationNumber F + a = 2^m + min (a/m) (codeSize (m-1)) :=
  joint_example hm ha hh hh' (min_le_right _ _) (min_le_left _ _)

theorem parity_example (hm : 3 ≤ m) (hq : q ≤ codeSize (m-1)) (c : Bool) :
    ∃ F : Set (Euc m), flatExample F ∧ absent F = colorClass m c ∧
      illuminationNumber F = 2^(m-1) + q := by
  cases m with
  | zero => omega
  | succ n =>
    rw [Nat.succ_sub_one] at hq ⊢
    obtain ⟨C,hC,hc⟩ := code_subset hq
    let S := colorClass (n+1) c
    let T := liftSet (!c) C
    have ht : oneNeighbor T := by
      apply projected_one
      intro b
      have hs : projectedCode T b ⊆ C := by
        intro v hv
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
        exact (in_lift_set.mp (in_parity.mp hx).1).1
      exact fun v hv w hw => hc v (hs hv) w (hs hw)
    have hs (v) (hv : v ∈ T) (i) : flipAt v i ∈ S := by
      simpa [S,(in_lift_set.mp hv).2]
    have hr := prescribed_cuts hm S T
    refine ⟨_,prescribed_example hm S T,cut_absent hr,?_⟩
    have he := cuts_independent hm hr (color_separated c)
    change illuminationNumber _ + (colorClass (n+1) c).card = _ at he
    rw [prescribe_bad hm hs ht,color_card (by omega),Nat.succ_sub_one,pow_succ,
      show T.card = q from (card_lift_set _ _).trans hC] at he
    omega

end NearCube
