-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OppositeData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {f g : Word m → Fin m}

def lowWords (i : Fin m) := Finset.univ.filter (fun v : Word m => v i = false)

@[simp] theorem in_low_words : v ∈ lowWords i ↔ v i = false := by simp [lowWords]

theorem half_count (hi : i ∈ H) (hs : ∀ v ∈ C, opposite H v ∈ C) :
    (lowWords i ∩ C).card * 2 = C.card := by
  let U := lowWords i ∩ C
  have ht : U ∪ U.image (opposite H) = C := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with h|h
      · exact (Finset.mem_inter.mp h).2
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
      exact hs _ (Finset.mem_inter.mp hw).2
    intro hv
    by_cases h : v i = false
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨in_low_words.mpr h,hv⟩)
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨opposite H v,
      Finset.mem_inter.mpr ⟨in_low_words.mpr ?_,hs v hv⟩,opposite_twice _ v⟩)
    rw [opposite_switch hi]
    cases he : v i <;> simp_all
  have hd : Disjoint U (U.image (opposite H)) := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hh
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hh
    have h := in_low_words.mp (Finset.mem_inter.mp hv).1
    simp [opposite_switch hi,in_low_words.mp (Finset.mem_inter.mp hw).1] at h
  have he := congrArg Finset.card ht
  rw [Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ (opposite H).injective] at he
  rw [mul_two]
  exact he

theorem encode_injective (hi : i ∈ H) : Function.Injective
    (fun f : Word m → Fin m => fun w : ↥(lowWords i) => (f w.val,f (opposite H w.val))) := by
  intro f g h
  funext w
  by_cases hw : w i = false
  · exact congrArg Prod.fst (congrFun h ⟨w,in_low_words.mpr hw⟩)
  have hh : opposite H w ∈ lowWords i := by
    rw [in_low_words,opposite_switch hi]
    cases he : w i <;> simp_all
  have he := congrArg Prod.snd (congrFun h ⟨opposite H w,hh⟩)
  change f (opposite H (opposite H w)) = g (opposite H (opposite H w)) at he
  simpa only [opposite_twice] using he

end NearCube
