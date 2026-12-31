-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OpenServe
public import NearCube.FaceLift
public import NearCube.TrialStrict

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)}
  {x z : Euc m} {v u : Word m} {i j : Fin m} {A : Finset (Word m)}

theorem edge_to_face (he : meetsOpenEdges F) : meetsFaces 1 F := by
  intro H hH w
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hH
  obtain ⟨x,hx,_,hj⟩ := he w i
  exact ⟨x,hx,fun k hk => hj k (by simpa using hk)⟩

theorem edge_body (hm : 3 ≤ m) (hc : IsCompact F) (hv : Convex ℝ F)
    (ho : F ⊆ unitCube m) (he : meetsOpenEdges F) : IsConvexBody F :=
  face_body (k := 1) le_rfl (by omega) ⟨hc,hv,ho,edge_to_face he⟩

theorem slice_family {p : Euc n} (hK : IsConvexBody K)
    (ho : K ⊆ unitCube n ×ˢ unitCube m) (he : meetsOpenEdges (sliceAt K p)) :
    sliceAt K p ∈ faceFamily m 1 := by
  have hsub : sliceAt K p ⊆ unitCube m := fun x hx =>
    (ho (show (p,x) ∈ K from hx)).2
  refine ⟨?_,?_,hsub,edge_to_face he⟩
  · have hc : IsClosed (sliceAt K p) := hK.isClosed.preimage
      (show Continuous (fun x : Euc m => (p,x)) by fun_prop)
    exact (witness_unitCube_isConvexBody m).1.isCompact.of_isClosed_subset hc hsub
  intro x hx y hy a b ha hb hab
  have h := hK.convex (show (p,x) ∈ K from hx) (show (p,y) ∈ K from hy) ha hb hab
  change (a • p + b • p,a • x + b • y) ∈ K at h
  rw [← add_smul,hab,one_smul] at h
  exact h

theorem open_transfer {p b q : Euc n} {d : Euc m} {t : ℝ}
    (hK : IsConvexBody K) (ht : 0 < t) (ht' : t < 1) (hp : t • b + (1-t) • q = p)
    (hxe : edgePoint v i x) (hx : x ∈ sliceAt K b)
    (hq : meetsOpenEdges (sliceAt K q))
    (hpin : ∀ y ∈ sliceAt K p, edgePoint v i y → z = y)
    (hd : Illuminates (sliceAt K b) d x) :
    servesAt (sliceAt K p) z d := by
  obtain ⟨y,hy,hy1,hy2⟩ := hq v i
  have hmem (u : Euc m) (hu : u ∈ sliceAt K b) :
      t • u + (1-t) • y ∈ sliceAt K p := by
    have h := hK.convex (show (b,u) ∈ K from hu) (show (q,y) ∈ K from hy)
      ht.le (sub_pos.mpr ht').le (by ring)
    change (t • b + (1-t) • q,t • u + (1-t) • y) ∈ K at h
    rw [hp] at h
    exact h
  have he : edgePoint v i (t • x + (1-t) • y) := by
    constructor
    · change t * x i + (1-t) * y i ∈ Set.Ioo (0:ℝ) 1
      exact convex_Ioo (0:ℝ) 1 hxe.1 hy1 ht.le (sub_pos.mpr ht').le (by ring)
    intro k hk
    change t * x k + (1-t) * y k = cubeCorner v k
    rw [hxe.2 k hk,hy2 k hk]
    ring
  have hz := hpin _ (hmem x hx) he
  intro a ha hb
  refine trial_strict ha ?_ hd
  intro u hu
  have h := hb _ (hmem u hu)
  rw [hz,map_add,map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at h
  exact le_of_mul_le_mul_left (le_of_add_le_add_right h) ht

end NearCube
