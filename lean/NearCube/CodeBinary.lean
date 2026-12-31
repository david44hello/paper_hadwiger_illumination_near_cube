-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeVolume

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m h a q k : ℕ} {S T U C : Finset (Word m)} {F : Set (Euc m)} {c : Bool}

abbrev BitVector (k : ℕ) := Fin k → ZMod 2

def bitSum (f : Fin m → BitVector k) (v : Word m) : BitVector k :=
  ∑ i, if v i then f i else 0

theorem bit_double (x : BitVector k) : x + x = 0 := by
  funext i
  change x i + x i = (0 : ZMod 2)
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem bit_sum_flip (f : Fin m → BitVector k) (v : Word m) (i : Fin m) :
    bitSum f (flipAt v i) = bitSum f v + f i := by
  have h (j : Fin m) : (if flipAt v i j then f j else 0) =
      (if v j then f j else 0) + (if j = i then f i else 0) := by
    by_cases hj : j = i
    · subst j; cases hi : v i <;> simp [flipAt,hi,bit_double]
    simp [flipAt,hj]
  unfold bitSum
  simp only [h,Finset.sum_add_distrib]
  simp

theorem bit_card (k : ℕ) : Fintype.card (BitVector k) = 2^k := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]

theorem bit_label_card (k : ℕ) : Fintype.card {v : BitVector k // v ≠ 0} = 2^k-1 := by
  rw [Fintype.card_subtype_compl (fun v : BitVector k => v = 0),bit_card]
  simp

theorem bit_labeling (h : m+1 = 2^k) :
    ∃ f : Fin m → BitVector k, Function.Injective f ∧ (∀ i, f i ≠ 0) ∧
      ∀ v, v ≠ 0 → ∃ i, f i = v := by
  let e : Fin m ≃ {v : BitVector k // v ≠ 0} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,bit_label_card,← h,Nat.add_sub_cancel])
  refine ⟨fun i => (e i).1,fun i j hij => e.injective (Subtype.ext hij),fun i => (e i).2,?_⟩
  intro v hv
  exact ⟨e.symm ⟨v,hv⟩,by simp⟩

theorem bit_separated {f : Fin m → BitVector k} (hinj : Function.Injective f)
    (hz : ∀ i, f i ≠ 0) (t : BitVector k) :
    separated 3 (Finset.univ.filter fun v => bitSum f v = t) := by
  intro v hv w hw hne
  have he := (Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hh := hamming_erase hi
  by_contra! h
  have hb : w ∈ codeBall (flipAt v i) := in_code_ball.mpr (by omega)
  rw [code_ball_form,Finset.mem_insert] at hb
  rcases hb with rfl|hb
  · rw [bit_sum_flip] at he
    exact hz i (add_left_cancel (he.symm.trans (add_zero _).symm))
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  rw [bit_sum_flip,bit_sum_flip,add_assoc] at he
  have h' : f i + f j = 0 := add_left_cancel (he.symm.trans (add_zero _).symm)
  have hij := hinj (add_left_cancel ((bit_double (f i)).trans h'.symm : f i + f i = f i + f j))
  subst j
  exact hne (flip_twice _ _).symm

theorem bit_cover {f : Fin m → BitVector k}
    (hon : ∀ v, v ≠ 0 → ∃ i, f i = v) (t : BitVector k) :
    coversWords (Finset.univ.filter fun v => bitSum f v = t) := by
  intro v
  by_cases he : t = bitSum f v
  · exact ⟨v,by simp [he],by simp⟩
  obtain ⟨i,hi⟩ := hon _ (sub_ne_zero.mpr he)
  exact ⟨flipAt v i,by simp [bit_sum_flip,hi,add_comm (bitSum f v)],(hamming_flip _ _).le⟩

end NearCube
