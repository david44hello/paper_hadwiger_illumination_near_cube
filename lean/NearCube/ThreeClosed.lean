-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ThreeData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {d : ℕ} {K : Set (Prism d)} {B : Set (Euc d)}
  {w : Word 3} {i j : Triple} {s t : ℝ} {a : Coords 3}
  {z : Prism d} {u : Euc d} {x : Euc 3} {f : Prism d →ₗ[ℝ] ℝ}

theorem three_closed (hK : IsConvexBody K) (w : Word 3) :
    IsCompact (edgeCell K w) := by
  let J := Icc (0:ℝ) (1/2)
  let D : Set (Prism d × ℝ × ℝ) := K ×ˢ (J ×ˢ J)
  let F (i : Triple) (q : Prism d × ℝ × ℝ) : Prism d :=
    (q.1.1, q.2.2 • q.1.2 + (1-q.2.2) • edgeAt w i q.2.1)
  have hc (i : Triple) : Continuous (F i) := by
    have he : Continuous (edgeAt w i) := by
      have heq : edgeAt w i = fun s : ℝ =>
          cubeCorner w + s • EuclideanSpace.single i (diagonal w i) := by
        funext s
        ext j
        change cubeCorner w j + (if j = i then s * diagonal w j else 0) =
          cubeCorner w j + s * (Pi.single i (diagonal w i) : Fin 3 → ℝ) j
        by_cases hj : j = i <;> simp [hj,Pi.single_apply]
      rw [heq]
      fun_prop
    unfold F
    fun_prop
  have hD : IsCompact D := hK.isCompact.prod (isCompact_Icc.prod isCompact_Icc)
  have he : edgeCell K w = (⋃ i, F i '' D) ∩ frontier K := by
    ext q
    constructor
    · rintro ⟨hq,i,s,t,x,hs,ht,hx,hq'⟩
      exact ⟨mem_iUnion.mpr ⟨i,((q.1,x),s,t),⟨hx,hs,ht⟩,Prod.ext rfl hq'.symm⟩,hq⟩
    · rintro ⟨hh,hq⟩
      obtain ⟨i,⟨p,s,t⟩,⟨hp,hs,ht⟩,rfl⟩ := mem_iUnion.mp hh
      exact ⟨hq,i,s,t,p.2,hs,ht,hp,rfl⟩
  rw [he]
  exact (isCompact_iUnion fun i => hD.image (hc i)).inter_right isClosed_frontier

end NearCube
