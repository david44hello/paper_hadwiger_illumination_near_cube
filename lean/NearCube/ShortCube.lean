-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeSmall
public import NearCube.PerfectChoice

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

def freeCube (b : Word m) (H : Finset (Fin m)) : Finset (Word m) :=
  Finset.univ.filter fun v => ∀ i ∉ H, v i = b i

def freeWords (C D : Finset (Word m)) : Finset (Word m) := C \ (D ∪ neighborsOf D)

@[simp] theorem in_free_cube : v ∈ freeCube b H ↔ ∀ i ∉ H, v i = b i := by
  simp [freeCube]

theorem free_flip (hv : v ∈ freeCube b H) (hi : i ∈ H) : flipAt v i ∈ freeCube b H := by
  apply in_free_cube.mpr
  intro j hj
  have hn : j ≠ i := fun h => hj (h.symm ▸ hi)
  simp [flipAt,hn,in_free_cube.mp hv j hj]

def faceFlip (b : Word m) (A : Finset (Fin m)) : Word m :=
  fun i => if i ∈ A then !b i else b i

theorem flip_face_inj (b : Word m) : Function.Injective (faceFlip b) := by
  intro A B he
  ext i
  have hh := congrFun he i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> cases hv : b i <;>
    simp [faceFlip,hv,ha,hb] at hh ⊢

theorem free_cube_card (b : Word m) (H : Finset (Fin m)) :
    (freeCube b H).card = 2^H.card := by
  have he : freeCube b H = H.powerset.image (faceFlip b) := by
    ext v
    constructor
    · intro hv
      let A := H.filter fun j => v j ≠ b j
      refine Finset.mem_image.mpr ⟨A,Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
      funext i
      by_cases hi : i ∈ H
      · cases h : b i <;> cases h' : v i <;> simp [faceFlip,A,hi,h,h']
      simp [faceFlip,A,hi,in_free_cube.mp hv i hi]
    intro hv
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hv
    exact in_free_cube.mpr fun i hi => by
      have hn : i ∉ A := fun h => hi (Finset.mem_powerset.mp ha h)
      simp [faceFlip,hn]
  rw [he,Finset.card_image_of_injective _ (flip_face_inj b),Finset.card_powerset]

def faceDegree (H : Finset (Fin m)) (U : Finset (Word m)) (v : Word m) : ℕ :=
  (H.filter fun i => flipAt v i ∈ U).card

theorem face_double_count (H : Finset (Fin m)) (U V : Finset (Word m)) :
    ∑ v ∈ U, faceDegree H V v = ∑ v ∈ V, faceDegree H U v := by
  have count (i : Fin m) :
      (U.filter fun v => flipAt v i ∈ V).card = (V.filter fun v => flipAt v i ∈ U).card := by
    have he : (U.filter fun v => flipAt v i ∈ V) =
        (V.filter fun v => flipAt v i ∈ U).image (fun v => flipAt v i) := by
      ext v
      constructor
      · intro hv
        obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_image.mpr ⟨flipAt v i,Finset.mem_filter.mpr
          ⟨hv,by rwa [flip_twice]⟩,flip_twice _ _⟩
      intro hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      simpa [flip_twice,and_comm] using hw
    rw [he,Finset.card_image_of_injective _ (bit_flip_inj i)]
  have total (U V : Finset (Word m)) :
      ∑ v ∈ U, faceDegree H V v = ∑ i ∈ H, (U.filter fun v => flipAt v i ∈ V).card := by
    calc
      _ = ∑ v ∈ U, ∑ i ∈ H, if flipAt v i ∈ V then 1 else 0 := by simp [faceDegree]
      _ = _ := by rw [Finset.sum_comm]; simp
  rw [total,total]
  exact Finset.sum_congr rfl fun i _ => count i

end NearCube
