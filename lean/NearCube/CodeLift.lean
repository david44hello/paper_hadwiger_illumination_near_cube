-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeData
public import NearCube.FlatPool

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {v w u : Word m} {x y : Word (m+1)} {c : Bool} {i : Fin m}

def codeBall (v : Word m) : Finset (Word m) :=
  Finset.univ.filter (fun w => hammingDist v w ≤ 1)

def dropBit (x : Word (m+1)) : Word m := fun i => x i.succ

def liftBit (c : Bool) (v : Word m) : Word (m+1) :=
  let x : Word (m+1) := Fin.cons false v
  if oddWord x = c then x else flipAt x 0

def liftSet (c : Bool) (T : Finset (Word m)) : Finset (Word (m+1)) :=
  T.image (liftBit c)

theorem hamming_flip (v : Word m) (i : Fin m) : hammingDist v (flipAt v i) = 1 := by
  unfold hammingDist
  rw [Finset.card_eq_one]
  refine ⟨i,?_⟩
  ext j
  simp only [Finset.mem_filter,Finset.mem_singleton,Finset.mem_univ,true_and]
  by_cases hj : j = i
  · subst j; cases h : v i <;> simp [flipAt,h]
  simp [flipAt,hj]

theorem hamming_erase (hi : v i ≠ w i) : hammingDist (flipAt v i) w + 1 = hammingDist v w := by
  have hmem : i ∈ Finset.univ.filter (fun k => v k ≠ w k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  have he : Finset.univ.filter (fun k => flipAt v i k ≠ w k) =
      (Finset.univ.filter fun k => v k ≠ w k).erase i := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,true_and]
    by_cases hj : j = i
    · subst j; cases h : v i <;> cases h' : w i <;> simp [flipAt,h,h'] at hi ⊢
    simp [flipAt,hj]
  unfold hammingDist
  rw [he,Finset.card_erase_add_one hmem]

@[simp] theorem in_code_ball : w ∈ codeBall v ↔ hammingDist v w ≤ 1 := by simp [codeBall]

theorem code_ball_form (v : Word m) : codeBall v = insert v (Finset.univ.image (flipAt v)) := by
  ext w
  rw [in_code_ball,Finset.mem_insert]
  constructor
  · intro h
    by_cases he : v = w
    · exact Or.inl he.symm
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    have hh := hamming_erase hi
    exact Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,
      eq_of_hammingDist_eq_zero (by omega)⟩)
  rintro (rfl|h)
  · simp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  rw [hamming_flip]

theorem code_ball_card (v : Word m) : (codeBall v).card = m+1 := by
  rw [code_ball_form,Finset.card_insert_of_notMem,Finset.card_image_of_injective _
    (flip_bit_inj v),Finset.card_univ,Fintype.card_fin]
  intro h
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  exact flip_distinct _ _ hi

@[simp] theorem drop_flip_zero (x : Word (m+1)) : dropBit (flipAt x 0) = dropBit x := by
  funext j
  simp [dropBit,flipAt]

@[simp] theorem drop_flip_succ (x : Word (m+1)) (i : Fin m) :
    dropBit (flipAt x i.succ) = flipAt (dropBit x) i := by
  funext j
  by_cases hj : j = i
  · subst j; simp [flipAt,dropBit]
  simp [flipAt,dropBit,hj]

@[simp] theorem drop_lift (c : Bool) (v : Word m) : dropBit (liftBit c v) = v := by
  unfold liftBit
  have he : dropBit (m := m) (Fin.cons false v) = v := by funext i; simp [dropBit]
  dsimp only
  split <;> simp [he]

@[simp] theorem odd_lift (c : Bool) (v : Word m) : oddWord (liftBit c v) = c := by
  unfold liftBit
  dsimp only
  split
  · assumption
  rename_i h
  rw [odd_flip]
  generalize oddWord (Fin.cons false v : Word (m+1)) = b at h ⊢
  cases b <;> cases c <;> simp_all

theorem lift_inj (c : Bool) : Function.Injective (liftBit (m := m) c) :=
  Function.LeftInverse.injective (g := dropBit) (drop_lift c)

theorem same_lift (h : dropBit x = dropBit y) (hc : oddWord x = oddWord y) : x = y := by
  have h0 : x 0 = y 0 := by
    by_contra hne
    have hh : x = flipAt y 0 := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · cases h1 : x 0 <;> cases h2 : y 0 <;> simp [flipAt,h1,h2] at hne ⊢
      simpa [dropBit,flipAt] using congrFun h j
    rw [hh,odd_flip] at hc
    cases h : oddWord y <;> simp [h] at hc
  funext i
  exact Fin.cases h0 (fun j => congrFun h j) i

@[simp] theorem lift_drop (x : Word (m+1)) : liftBit (oddWord x) (dropBit x) = x :=
  same_lift (drop_lift _ _) (odd_lift _ _)

theorem ball_neighbor (x : Word (m+1)) (v : Word m) :
    v ∈ codeBall (dropBit x) ↔ ∃ i, flipAt x i = liftBit (!oddWord x) v := by
  rw [code_ball_form,Finset.mem_insert]
  constructor
  · rintro (rfl|h)
    · exact ⟨0,same_lift (by simp) (by simp)⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨i.succ,same_lift (by simp) (by simp)⟩
  rintro ⟨i,he⟩
  have hd := congrArg dropBit he
  rw [drop_lift] at hd
  rw [← hd]
  refine Fin.cases ?_ (fun k => ?_) i
  · exact Or.inl (drop_flip_zero _)
  exact Or.inr (by rw [drop_flip_succ]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))

end NearCube
