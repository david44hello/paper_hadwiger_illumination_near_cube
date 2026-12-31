-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OppositeData
public import NearCube.OppositeScale

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {f g : Word m → Fin m}

def pairFaces (m k : ℕ) : Finset (Word m × Finset (Fin m)) :=
  Finset.univ.filter (fun p => p.2.card = pairBits k ∧ ∀ i ∈ p.2, p.1 i = false)

def describeFace (p : Word m × Finset (Fin m)) : Fin m → Option Bool :=
  fun i => if i ∈ p.2 then none else some (p.1 i)

theorem pair_face_count (m k : ℕ) : (pairFaces m k).card ≤ 3^m := by
  have hi : Set.InjOn (@describeFace m) (pairFaces m k : Set _) := by
    rintro ⟨v,H⟩ hv ⟨w,L⟩ hw he
    have h (i) := congrFun he i
    have hHL : H = L := by
      ext i
      have ht := h i
      by_cases ha : i ∈ H <;> by_cases hb : i ∈ L <;>
        simp [describeFace,ha,hb] at ht ⊢
    subst L
    refine Prod.ext (show v = w from ?_) rfl
    funext i
    by_cases ha : i ∈ H
    · exact ((Finset.mem_filter.mp hv).2.2 i ha).trans ((Finset.mem_filter.mp hw).2.2 i ha).symm
    simpa [describeFace,ha] using h i
  rw [← Finset.card_image_of_injOn hi]
  exact (Finset.card_le_univ _).trans_eq (by simp)

theorem normalize_face (b : Word m) (hh : H.card = pairBits k) :
    ∃ v, (v,H) ∈ pairFaces m k ∧ freeCube b H = freeCube v H := by
  let v := fun i => if i ∈ H then false else b i
  refine ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh,fun i h => by simp [v,h]⟩,?_⟩
  ext w
  rw [in_free_cube,in_free_cube]
  exact forall_congr' fun i => forall_congr' fun hi => by simp [v,hi]

end NearCube
