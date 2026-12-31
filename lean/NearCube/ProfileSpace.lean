-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Profiles

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

private theorem face_isCompact (m k : ℕ) (j : Label m k) :
    IsCompact (face m k j) := by
  have hQ : IsCompact (unitCube m) :=
    (witness_unitCube_isConvexBody m).1.isCompact
  rcases j with _ | ⟨H, w⟩
  · exact hQ
  · change IsCompact (unitCube m ∩
      {x : Euc m | ∀ i ∉ H.val, x i = cubeCorner w i})
    apply hQ.inter_right
    have heq :
        {x : Euc m | ∀ i ∉ H.val, x i = cubeCorner w i} =
          ⋂ i : Fin m, ⋂ (_ : i ∉ H.val),
            {x : Euc m | x i = cubeCorner w i} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rw [heq]
    refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
    have hi : Continuous (fun x : Euc m => x i) :=
      (EuclideanSpace.proj i : Euc m →L[ℝ] ℝ).continuous
    exact isClosed_eq hi continuous_const

theorem profile_compact (m k : ℕ) : CompactSpace (Profile m k) := by
  letI : ∀ j : Label m k, CompactSpace ↥(face m k j) :=
    fun j => isCompact_iff_compactSpace.mp (face_isCompact m k j)
  unfold Profile
  infer_instance

theorem profile_family {m k : ℕ} (p : Profile m k) :
    hull p ∈ faceFamily m k ∧ start p ∈ hull p := by
  have hpoly : IsPolytope (hull p) := by
    have hs : (Set.range fun j : Label m k => (p j).val).Finite :=
      Set.finite_range _
    refine ⟨hs.toFinset, ?_⟩
    unfold hull
    rw [hs.coe_toFinset]
  have hmem (j : Label m k) : (p j).val ∈ hull p := by
    unfold hull
    apply subset_convexHull ℝ
    exact ⟨j, rfl⟩
  refine ⟨⟨hpoly.isCompact, hpoly.convex, ?_, ?_⟩, hmem none⟩
  · unfold hull
    refine convexHull_min ?_ (witness_unitCube_isConvexBody m).1.convex
    rintro _ ⟨j, rfl⟩
    rcases j with _ | ⟨H, w⟩
    · exact (p none).property
    · exact (p (some (H, w))).property.1
  · intro H hH w
    let j : Label m k := some (⟨H, hH⟩, w)
    exact ⟨(p j).val, hmem j, (p j).property.2⟩

end NearCube
