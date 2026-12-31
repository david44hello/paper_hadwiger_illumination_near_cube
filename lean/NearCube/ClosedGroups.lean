-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SavingLocal
public import NearCube.OpenBase
public import NearCube.OpenServe

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n k : ℕ} {B G : Set (Euc n)} {K : Set (Euc n × Euc m)}
  {p u : Euc n} {z : Euc m} {D : Finset (Word m)} {A : Finset (Word n × Word m)}
  {Z : Set (Euc m)} {d : Word m → Euc m}

variable {b : Word n}

theorem other_label (hb : p ≠ cubeCorner b) : ∃ w, w ≠ b ∧ trialAgrees w p := by
  obtain ⟨w,hw⟩ := agrees_exists p
  by_cases h : w = b
  case neg => exact ⟨w,h,hw⟩
  subst w
  have hi : ∃ i, p i ≠ cubeCorner b i := by
    by_contra! he
    exact hb (by ext i; exact he i)
  obtain ⟨i,hi⟩ := hi
  refine ⟨flipAt b i,?_,agrees_flip hw (i := i) (abs_pos.mpr (sub_ne_zero.mpr hi))⟩
  intro he
  have hh := congrFun he i
  cases h : b i <;> simp [flipAt,h] at hh

theorem other_groups (hn : 1 ≤ n) (hG : IsCompact G) (ho : G ⊆ unitCube n)
    (hb : cubeCorner b ∉ G) :
    let S := Finset.univ.erase b
    ∃ (C : ↥S → Set (Euc n)) (u : ↥S → Euc n),
      (∀ w, IsCompact (C w)) ∧ (∀ p ∈ G, ∃ w, p ∈ C w) ∧
      ∀ w, ∀ p ∈ C w, p + u w ∈ interior (unitCube n) := by
  intro S
  let O (w : ↥S) := {p | Illuminates (unitCube n) (diagonal w.val) p}
  have hop (w : ↥S) : IsOpen (O w) := isOpen_illuminated_points _ _
  have hcov : G ⊆ ⋃ w, O w := by
    intro p hp
    obtain ⟨w,hw,ha⟩ := other_label (show p ≠ cubeCorner b from fun he => hb (he ▸ hp))
    refine mem_iUnion.mpr ⟨⟨w,Finset.mem_erase.mpr ⟨hw,Finset.mem_univ _⟩⟩,?_,(open_base (ho hp) ha).1⟩
    intro he
    let i : Fin n := ⟨0,hn⟩
    have hi := congrArg (fun x : Euc n => x i) he
    cases h : w i <;> norm_num [diagonal,signedVertex,h] at hi
  obtain ⟨C,hC,hc,hs⟩ := exists_subset_iUnion_closed_subset hG.isClosed hop
    (fun _ _ => Set.toFinite _) hcov
  have hex (w : ↥S) := group_step (witness_unitCube_isConvexBody n).1
    (show G ∩ C w ⊆ unitCube n from fun _ h => ho h.1)
    (hG.inter_right (hc w)) (u := diagonal w.val) (fun _ h => hs w h.2)
  choose u hu using hex
  refine ⟨fun w => G ∩ C w,u,fun w => hG.inter_right (hc w),?_,hu⟩
  intro p hp
  obtain ⟨w,hw⟩ := mem_iUnion.mp (hC hp)
  exact ⟨w,hp,hw⟩

end NearCube
