-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.AffineFrame
public import NearCube.CoreBoth
public import NearCube.CrossNearest
public import NearCube.CrossOutside
public import NearCube.CrossFree
public import NearCube.PatchDoubles

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {w v : Word n} {i j : Fin n} {x y p : Euc n}
  {r a A h δ γ η C q β B g : ℝ}

theorem half_in_cross (hin : thickHalf n 0.316 ⊆ K) :
    box (0:Euc n) (1/2) ⊆ interior K := by
  intro x hx
  let w := fun _ : Fin n => true
  have ht : overflow (reflectAt w x) 0 0 < 0.316 := by
    have he (i : Fin n) : max (|reflectAt w x i - 0 * (0:Coords n) i| - 1/2) 0 = 0 := by
      have hi : |x i| ≤ 1/2 := by simpa using hx i
      simpa [reflected_abs] using max_eq_right (sub_nonpos.mpr hi)
    simp only [overflow,he,Finset.sum_const_zero]
    norm_num
  simpa using interior_of_overflow_lt hin ht

theorem cross_nearest (hK : IsConvexBody K) (ho : K ⊆ Q n)
    (hin : thickHalf n 0.316 ⊆ K) (hh : crossParams A h B g) :
    nearestOnly K A h B g := by
  intro w i x hx
  rcases patch_near hx (patch_plain hK ho (half_in_cross hin)) with hn|⟨v,hv,j,hj,hn,hd⟩
  · exact hn
  have hh' : crossParams B g A h := by
    rcases hh with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
      norm_num [crossParams]
  exfalso
  rcases hv with rfl | rfl
  · exact cross_exclude hK ho (enlarged_lights hin) hh hx.1.1 hj hn
      (hx.2.1 j hj).1 (hx.2.1 j hj).2 hd
  · exact cross_exclude hK ho (enlarged_lights hin) hh' hx.1.1 hj hn
      ((patch_reverse hx.2).1 j hj).1 ((patch_reverse hx.2).1 j hj).2 hd

theorem cross_fixed (hK : IsConvexBody K) (ho : K ⊆ Q n)
    (hin : thickHalf n 0.316 ⊆ K) (hf : failed K w i) :
    ∃ x, fixedLocal K w x (1/2) ∧ depth w x i ≤ 0.269 ∧ guardStep K w x i i (1/2) 0 0.147 := by
  have hh : crossParams 0 0.316 0.23 0.341 := .inl ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨x,hx,hf'⟩ := patch_miss hf 0 0.316 0.23 0.341 (otherEndLight w i 0.169)
  have hl := enlarged_lights hin
  have hm := hx.1.1
  have hw : orthant w x := by
    rcases cross_nearest hK ho hin hh w i x hx with hw|hw
    · exact hw
    exfalso
    apply hf'
    apply cross_free hK ho hl hm hw
    have hh' : crossParams 0.23 0.341 0 0.316 := .inr (.inl ⟨rfl,rfl,rfl,rfl⟩)
    intro j hj
    exact (cross_outside hK ho hl hh' hm hw (fun l h => (hx.2.1 l h).2)
      (patch_doubles hx.2 (.inr rfl)) j hj).trans (by norm_num)
  have hi := cross_designated hK ho hl hm hw hf'
  have hout := cross_outside hK ho hl hh hm hw (fun l h => (hx.2.1 l h).1)
    (patch_doubles hx.2 (.inl rfl))
  have he : blocksTest K w x i i 0 0.169 := hf'
  have hc := supported_cross hin
  refine ⟨x,⟨hK.frontier_subset hm,?_,?_⟩,by linarith,?_⟩
  · intro j
    by_cases e : j = i
    · subst j; linarith
    exact (hout j e).trans_lt (by norm_num)
  · intro j
    by_cases e : j = i
    · subst j
      exact core_guard hK hc (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm he
    have hs : singleTest i j 0 0.316 = singleTest j j 0 0.316 := by
      funext l
      simp [singleTest]
    have hb : blocksTest K w x j j 0 0.316 := by
      simpa only [blocksTest,hs] using (hx.2.1 j e).1
    exact core_guard hK hc (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hm hb
  · exact core_guard hK hc (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hm he

theorem cross_frame (hn : 2 ≤ n) (hK : IsConvexBody K) (ho : K ⊆ Q n)
    (hin : thickHalf n 0.316 ⊆ K)
    (hc : (n-1) * (2 * deficit K * hammingVolume n 5) <
      Nat.choose (n-1) ((20*(n-1)-1)/100)) :
    denseImage K (2 * deficit K * hammingVolume n 6) := by
  have hm : modelParams (1/2) 0.316 0.147 0.315 0.001 0.269 0.369 1.33 0.584 0.60 :=
    Or.inr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hh : crossParams 0.147 0.315 0.147 0.315 := .inr (.inr ⟨rfl,rfl,rfl,rfl⟩)
  refine affine_frame hn hK ho hm (half_in_cross hin) (supported_cross hin)
    (fun _ => (half_in_cross hin).trans interior_subset) (fun _ => hin)
    (s := (20*(n-1)-1)/100) (by omega) ?_ hc
    (fun _ _ hf => cross_fixed hK ho hin hf) (cross_nearest hK ho hin hh) ?_
  · have h1 : 100 * ((20*(n-1)-1)/100:ℕ) ≤ 20 * (n-1) := by omega
    have h2 : 100 * (((20*(n-1)-1)/100:ℕ):ℝ) ≤ 20 * ((n-1:ℕ):ℝ) := by exact_mod_cast h1
    linarith
  intro w i x hx v hv hn' j hj
  have ht (l) (hl : l ≠ i) : blocksTest K v x i l 0.147 0.315 :=
    hv.elim (fun e => e.symm ▸ (hx.2.1 l hl).1) (fun e => e.symm ▸ (hx.2.1 l hl).2)
  have hb := cross_outside hK ho (enlarged_lights hin) hh hx.1.1 hn' ht
    (patch_doubles hx.2 hv) j hj
  exact ⟨hb.trans_lt (by norm_num),.inl (hb.trans (by norm_num))⟩

end NearCube
