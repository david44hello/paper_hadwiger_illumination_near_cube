-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ShortReserve
public import NearCube.RandomChoice

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {f g : Word m → Fin m}

def opposite (H : Finset (Fin m)) : Equiv.Perm (Word m) :=
  let p := fun v => faceFlip v H
  have h : Function.Involutive p := by
    intro v
    funext j
    by_cases hj : j ∈ H <;> simp [p,faceFlip,hj]
  ⟨p,p,h,h⟩

@[simp] theorem opposite_twice (H : Finset (Fin m)) (v : Word m) :
    opposite H (opposite H v) = v := (opposite H).left_inv v

theorem opposite_same (H : Finset (Fin m)) (v : Word m) (hi : i ∉ H) :
    opposite H v i = v i := by change faceFlip v H i = _; simp [faceFlip,hi]

theorem opposite_switch (hi : i ∈ H) (v : Word m) : opposite H v i = !v i := by
  change faceFlip v H i = _
  simp [faceFlip,hi]

theorem opposite_cube (hv : v ∈ freeCube b H) : opposite H v ∈ freeCube b H :=
  in_free_cube.mpr fun j hj => (opposite_same H v hj).trans (in_free_cube.mp hv j hj)

def pairSet (b : Word m) (H : Finset (Fin m)) (D : Finset (Word m)) :=
  let R := freeWords (freeCube b H) D
  R ∩ R.image (opposite H)

theorem mem_pair_set : v ∈ pairSet b H D ↔
    v ∈ freeWords (freeCube b H) D ∧ opposite H v ∈ freeWords (freeCube b H) D := by
  rw [pairSet,Finset.mem_inter]
  refine and_congr_right fun _ => ⟨?_,fun h => Finset.mem_image.mpr ⟨_,h,opposite_twice _ _⟩⟩
  rintro h
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
  rwa [opposite_twice]

theorem pair_set_bound (hd : separated 5 D) (b : Word m) (hh : 14 ≤ H.card) :
    7 * 2^H.card ≤ 10 * (pairSet b H D).card := by
  let R := freeWords (freeCube b H) D
  have hs : R ∪ R.image (opposite H) ⊆ freeCube b H := by
    intro v hv
    rcases Finset.mem_union.mp hv with h|h
    · exact (Finset.mem_sdiff.mp h).1
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
    exact opposite_cube (Finset.mem_sdiff.mp hu).1
  have h1 := Finset.card_le_card hs
  rw [free_cube_card] at h1
  have h2 := Finset.card_union_add_card_inter R (R.image (opposite H))
  rw [Finset.card_image_of_injective _ (opposite H).injective] at h2
  have h3 : 91 * 2^H.card ≤ 106 * R.card := reserve_full hd b hh
  change _ ≤ 10 * (R ∩ R.image (opposite H)).card
  omega

end NearCube
