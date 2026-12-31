-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeLower
public import NearCube.OpenResolve

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k : ℕ} {S T P U : Finset (Word m)} {v u w : Word m}
  {i j : Fin m} {c : Bool} {F : Set (Euc m)} {r : Word m → Coords m}
  {x z : Euc m} {a b : Coords m} {δ : ℝ}

def edgeRadii (F : Set (Euc m)) (r : Word m → Coords m) : Prop :=
  ∀ v ∈ absent F, contactRadii F v (r v)

theorem choose_radii (hF : openBody F) : ∃ r, edgeRadii F r := by
  have hh (v) (hv : v ∈ absent F) := get_radii hF.1.isCompact hF.2.2 hF.2.1
    (v := v) (Finset.mem_filter.mp hv).2
  choose! r hr using hh
  exact ⟨r,hr⟩

theorem edge_cut_radii (hF : openBody F) (hr : edgeRadii F r) :
    cutRadii (absent F) r := by
  constructor
  · intro v hv i
    obtain ⟨hp,⟨x,_,hx,he⟩,_⟩ := hr v hv i
    exact ⟨hp,he.trans_le (edge_gap_lt hx).le⟩
  intro v hv i hu
  obtain ⟨x,hx,he,heq⟩ := (hr v hv i).2.1
  have hh := (hr _ hu i).2.2 x hx (edge_point_flip he)
  rw [heq]
  exact (add_le_add (le_refl _) hh).trans_eq (gap_flip (hF.2.1 hx) i)

theorem edge_row_test (hv : prefers a v) (hw : ∀ j, 0 < b j)
    (hs : 0 < |a i|) (hpos : ∀ j, 0 < r v j)
    (hc : ∀ j, |a i| * r v i ≤ |a j| * r v j)
    (hrow : cutRow r (flipAt v i) b i) :
    form a (inwardAt (flipAt v i) b) < 0 := by
  rw [cutRow,flip_twice] at hrow
  have hl : |a i| * b i < ∑ j ∈ Finset.univ.erase i, |a j| * b j := by
    calc
      _ = |a i| * r v i * (b i / r v i) := by field_simp [(hpos i).ne']
      _ < |a i| * r v i * (∑ j ∈ Finset.univ.erase i, b j / r v j) :=
        mul_lt_mul_of_pos_left hrow (mul_pos hs (hpos i))
      _ ≤ _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        exact (mul_le_mul_of_nonneg_right (hc j) (div_pos (hw j) (hpos j)).le).trans_eq
          (by field_simp [(hpos j).ne'])
  rw [form_apply,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hi : a i * inwardAt (flipAt v i) b i = |a i| * b i := by
    change a i * (trialSign (flipAt v i) i * b i) = _
    have h : trialSign (flipAt v i) i = -trialSign v i := by
      cases h : v i <;> simp [trialSign,flipAt,h]
    rw [← mul_assoc,h,mul_neg,hv,neg_neg]
  have ho : ∑ j ∈ Finset.univ.erase i, a j * inwardAt (flipAt v i) b j =
      -(∑ j ∈ Finset.univ.erase i, |a j| * b j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    change a j * (trialSign (flipAt v i) j * b j) = _
    have h : trialSign (flipAt v i) j = trialSign v j := by
      simp [trialSign,flipAt,(Finset.mem_erase.mp hj).1]
    rw [← mul_assoc,h,hv,neg_mul]
  rw [hi,ho,← sub_eq_add_neg,sub_neg]
  exact hl

theorem edge_row_light (hm : 3 ≤ m) (hF : openBody F) (hr : edgeRadii F r)
    (hv : v ∈ absent F) (hb : ∀ j, 0 < b j) (hrow : cutRow r (flipAt v i) b i)
    (hz : z ∈ F) (hc : ∀ k, k ≠ i → z k = cubeCorner v k) :
    Illuminates F (inwardAt (flipAt v i) b) z := by
  obtain ⟨hag,hpt⟩ := radii_agrees hF.2.1 (v := v) (Finset.mem_filter.mp hv).2 hz hc
  have hd : pointsIn (flipAt v i) (inwardAt (flipAt v i) b) := ⟨_,hb,rfl⟩
  refine serves_light hF.1 hz (points_ne (by omega) hd)
    (serves_of_agrees (hF.2.1 hz) hd hag ?_)
  intro a ha hl u hu hne
  have hag' := (open_preference hF.2.1 hF.2.2 (hF.2.1 hz) (v := u) ⟨a,ha,hl,hu⟩).2.2
  have he := (agrees_on_edge hag' hc).resolve_right hne
  subst u
  exact edge_row_test hu hb (hl.trans (open_loss_strict hF.2.1 hF.2.2 ha hu hl i))
    (fun j => (hr v hv j).1) (radii_bound hF.2.1 (hr v hv) hz (hpt hag') ha hu) hrow

end NearCube
