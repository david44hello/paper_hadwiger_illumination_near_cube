-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ClipBounds
public import NearCube.CenterChoice
public import NearCube.FairFlip

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

def shortSign (C : Finset (Word m)) (T : ℝ) (w : Word m) : Euc m :=
  WithLp.toLp 2 fun i => meshSign (w i) * if flipAt w i ∈ C then T/3 else 1

def gapDirection (r T : ℝ) (P : GridCenters m) (w : Word m) : Euc m :=
  if w ∈ P.centers then clipped r (combineMesh w (P.draw w)) else shortSign P.centers T w

def gapList (r T : ℝ) (P : GridCenters m) :=
  (Finset.univ \ P.omitted).image (gapDirection r T P)

def gapPool (r T : ℝ) (P : Word n → GridCenters m) (p : Euc n) : Set (Euc m) :=
  {d | ∃ b, trialAgrees b p ∧ d ∈ gapList r T (P b)}

def gapMissing (K : Set (Euc n × Euc m)) (T : ℝ) (χ : Word n → Bool) (b : Word n) :=
  byParity (farWords (sliceAt K (cubeCorner b)) T) (χ b)

variable {P : GridCenters m}

theorem gap_center_mem (hw : w ∈ P.centers) (ho : w ∉ P.omitted) :
    clipped r (combineMesh w (P.draw w)) ∈ gapList r T P :=
  Finset.mem_image.mpr ⟨w,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ho⟩,ite_eq_left hw⟩

theorem gap_short_mem (hs : P.omitted ⊆ P.centers) (hw : w ∉ P.centers) :
    shortSign P.centers T w ∈ gapList r T P :=
  Finset.mem_image.mpr ⟨w,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => hw (hs h)⟩,ite_eq_right hw⟩

theorem gap_plain_mem (hs : P.omitted ⊆ P.centers) (hw : w ∉ P.centers ∪ neighborsOf P.centers) :
    signedVertex w ∈ gapList r T P := by
  have he : shortSign P.centers T w = signedVertex w := by
    ext i
    have hn : flipAt w i ∉ P.centers := fun h => hw (Finset.mem_union_right _ (in_neighbors.mpr ⟨i,h⟩))
    change meshSign (w i) * (if flipAt w i ∈ P.centers then T/3 else 1) = meshSign (w i)
    rw [ite_eq_right hn,mul_one]
  rw [← he]
  exact gap_short_mem hs (fun h => hw (Finset.mem_union_left _ h))

theorem signed_ne (hm : 0 < m) (w : Word m) : signedVertex w ≠ 0 := by
  intro he
  let i : Fin m := ⟨0,hm⟩
  have h : |signedVertex w i| = 1 := mesh_sign_abs _
  simp [he] at h

theorem short_sign_ne (hm : 0 < m) (ht : 0 < T) (C : Finset (Word m)) (w : Word m) :
    shortSign C T w ≠ 0 := by
  intro he
  let i : Fin m := ⟨0,hm⟩
  have h : 0 < |shortSign C T w i| := by
    change 0 < |meshSign (w i) * (if flipAt w i ∈ C then T/3 else 1)|
    rw [abs_mul,mesh_sign_abs]
    split <;> positivity
  simp [he] at h

end NearCube
