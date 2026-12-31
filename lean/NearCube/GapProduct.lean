-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.GapCount
public import NearCube.GapMany
public import NearCube.GapSmall

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

variable {g : GapData α} {χ : Word n → Bool} {P : Word n → GridCenters m}
  {b : Word n} {U : Set (Euc m)}

theorem GapFamily.core_interior (f : GapFamily g K T χ P) :
    (0:Euc m) ∈ interior (scaledCore m α (T/20)) := by
  have ht := f.tiny
  have hc : box (0:Euc m) 0.1 ⊆ scaledCore m α (T/20) := by
    apply core_box (by linarith : T/20 < 1)
    · intro i; simp;linarith
    have he : 0.1 ≤ (1-T/20)*α := by nlinarith [g.alphaLower]
    simp only [PiLp.zero_apply,abs_zero,Finset.sum_const_zero,zero_add]
    linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) m)]
  exact interior_mono hc (strict_box_mem_interior (by simp;norm_num))

theorem GapFamily.bound (f : GapFamily g K T χ P) (ha : alternatingParity χ)
    (hk : IsConvexBody K) (ho : K ⊆ unitCube n ×ˢ Q m) :
    illuminationNumber K + (gapCredit K T χ).card ≤ 2^(n+m) := by
  let D := fun b w => -gapDirection g.r T (P b) w
  have hop := open_slice_region (c := (0:Euc m)) hk.convex
    (fun p hp => f.zero hp)
  have hc (p) (hp : p ∈ interior (unitCube n)) : (p,(0:Euc m)) ∈ interior K := by
    apply interior_mono f.core
    rw [interior_prod_eq]
    exact ⟨hp,f.core_interior⟩
  rw [← f.credit]
  refine le_trans (Nat.add_le_add (open_product_step (L := pairedList (gapOmissions P) D)
    hk ho hop hc ?_) (le_refl _)) (paired_size _ _)
  intro p x hx
  obtain ⟨hp,hx'⟩ := ho hx
  have hl : ∃ d ∈ gapPool g.r T P p, Illuminates (sliceAt K p) (-d) x := by
    by_cases hh : manyBits g.r x
    · exact f.many hp hx' hh
    exact f.small ha hp hx' hx hh
  obtain ⟨d,⟨b,hb,hd⟩,hill⟩ := hl
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hd
  have hmem : w ∉ fiberOmissions (gapOmissions P) b := by
    rw [gap_fiber]
    exact (Finset.mem_sdiff.mp hw).2
  exact ⟨_,paired_member D hmem,(open_base hp hb).1,hill⟩

theorem gap_product (hg : GapReady g m) (ht : 0 < T) (hu : T ≤ g.ε/4)
    (hk : IsConvexBody K) (hi : unitCube n ×ˢ scaledCore m α (T/20) ⊆ K)
    (ho : K ⊆ unitCube n ×ˢ Q m) :
    illuminationNumber K + ((farBases (AffineEquiv.refl ℝ (Euc n)) K T).card+1)/2 ≤ 2^(n+m) := by
  obtain ⟨χ,ha,hc⟩ := gap_color_choice K T
  choose P hP using fun b => hg.choose (gapMissing K T χ b)
  have f : GapFamily g K T χ P := ⟨hg,ht,hu,hk.convex,hi,hP⟩
  exact (Nat.add_le_add (le_refl _) hc).trans (f.bound ha hk ho)

end NearCube
