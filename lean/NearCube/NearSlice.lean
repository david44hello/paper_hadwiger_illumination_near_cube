-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.NearLaw
public import NearCube.PrismCorners
public import NearCube.TrialData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F G : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y : Fin m → Mesh N} {w u : Word m} {S : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {P : Word m → ℝ} {c : Bool} {r t T ε η β : ℝ}

def projectFace (p x : Euc n) : Euc n :=
  WithLp.toLp 2 fun i => if p i = 0 then 0 else if p i = 1 then 1 else x i

theorem face_convex {U : Set (Euc n)} (hu : Convex ℝ U) (p : Euc n) :
    Convex ℝ (projectFace p ⁻¹' U) := by
  intro x hx y hy a b ha hb hab
  have he : projectFace p (a • x + b • y) = a • projectFace p x + b • projectFace p y := by
    ext i
    simp only [projectFace,PiLp.add_apply,PiLp.smul_apply,WithLp.ofLp_toLp,smul_eq_mul]
    split_ifs <;> simp [hab]
  rw [mem_preimage,he]
  exact hu hx hy ha hb hab

theorem face_vertex (p : Euc n) (b : Word n) :
    ∃ w, trialAgrees w p ∧ projectFace p (cubeCorner b) = cubeCorner w := by
  let w : Word n := fun i => if p i = 0 then false else if p i = 1 then true else b i
  refine ⟨w,fun i => ⟨fun h => by simp [w,h],fun h => by simp [w,h]⟩,?_⟩
  ext i
  simp only [projectFace,cubeCorner,w,WithLp.ofLp_toLp]
  split_ifs <;> simp_all

theorem face_hull {U : Set (Euc n)} (hu : Convex ℝ U) (hp : p ∈ unitCube n)
    (h : ∀ w, trialAgrees w p → cubeCorner w ∈ U) : p ∈ U := by
  have he : projectFace p p = p := by
    ext i
    simp only [projectFace,WithLp.ofLp_toLp]
    split_ifs <;> simp_all
  have hs : unitCube n ⊆ projectFace p ⁻¹' U := by
    apply cube_contained (face_convex hu p)
    intro b
    obtain ⟨w,hw,hw'⟩ := face_vertex p b
    rw [mem_preimage,hw']
    exact h w hw
  exact he ▸ (show projectFace p p ∈ U from hs hp)

theorem near_slice (hk : Convex ℝ K) (hp : p ∈ unitCube n)
    (h : ∀ b, trialAgrees b p → nearLaw (sliceAt K (cubeCorner b)) P ε) :
    nearLaw (sliceAt K p) P ε :=
  face_hull (near_law_convex hk P ε) hp h

end NearCube
