-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

private lemma subset_fst_image_of_extremePoints {d m : ℕ}
    {B : Set (Euc d)} {C : Set (Euc d × Euc m)}
    (hB : IsConvexBody B) (hc : IsCompact C) (hv : Convex ℝ C)
    (he : B.extremePoints ℝ ⊆ Prod.fst '' C) :
    B ⊆ Prod.fst '' C := by
  have hclosed : IsClosed (Prod.fst '' C) :=
    (hc.image continuous_fst).isClosed
  have hconv : Convex ℝ (Prod.fst '' C) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a c ha hc' hac
    exact ⟨a • p + c • q, hv hp hq ha hc' hac, rfl⟩
  have hkm : closure (convexHull ℝ (B.extremePoints ℝ)) = B := by
    apply closure_convexHull_extremePoints <;>
      first | exact hB.isCompact | exact hB.convex
  rw [← hkm]
  exact closure_minimal (convexHull_min he hconv) hclosed

theorem all_slices {d m k : ℕ} {B : Set (Euc d)} {K : Set (Euc d × Euc m)}
    (h : faceHyp k B K) :
    ∀ b ∈ B, sliceAt K b ∈ faceFamily m k := by
  rcases h with ⟨hB, hK, hsub, _, hext⟩
  intro b hb
  have hcube : sliceAt K b ⊆ unitCube m := by
    intro x hx
    exact (hsub (show (b, x) ∈ K from hx)).2
  refine ⟨?_, ?_, hcube, ?_⟩
  · have hcont : Continuous (fun x : Euc m => (b, x)) := by
      fun_prop
    have hclosed : IsClosed (sliceAt K b) :=
      hK.isClosed.preimage hcont
    exact (witness_unitCube_isConvexBody m).1.isCompact.of_isClosed_subset
      hclosed hcube
  · intro x hx y hy a c ha hc hac
    have hxy := hK.convex (show (b, x) ∈ K from hx)
      (show (b, y) ∈ K from hy) ha hc hac
    change (a • b + c • b, a • x + c • y) ∈ K at hxy
    rw [← add_smul, hac, one_smul] at hxy
    exact hxy
  · intro H hH w
    let S : Set (Euc d × Euc m) :=
      {p | ∀ i ∉ H, p.2 i = cubeCorner w i}
    have hSc : IsClosed S := by
      simp only [S, Set.setOf_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq ?_ continuous_const
      exact (EuclideanSpace.proj i : Euc m →L[ℝ] ℝ).continuous.comp
        continuous_snd
    have hSv : Convex ℝ S := by
      intro p hp q hq a c ha hc hac i hi
      change a * p.2 i + c * q.2 i = cubeCorner w i
      rw [hp i hi, hq i hi, ← add_mul, hac, one_mul]
    have hcontacts : B.extremePoints ℝ ⊆ Prod.fst '' (K ∩ S) := by
      intro e he
      obtain ⟨x, hx, hface⟩ := (hext e he).2.2.2 H hH w
      exact ⟨(e, x), ⟨hx, hface⟩, rfl⟩
    have hall : B ⊆ Prod.fst '' (K ∩ S) :=
      subset_fst_image_of_extremePoints hB
        (hK.isCompact.inter_right hSc) (hK.convex.inter hSv) hcontacts
    obtain ⟨⟨y, z⟩, ⟨hyz, hz⟩, hy⟩ := hall hb
    change y = b at hy
    subst y
    exact ⟨z, hyz, hz⟩

end NearCube
