-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Sampling

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r j : ℕ} {μ : ℝ}

theorem cap_product (L M : Sample n) (hd : Disjoint L M) (w : Fin n → ℝ)
    {a b t : ℝ} (ht : a + b < t) (j k : ℕ) :
    ((L.powersetCard j).filter fun A => sampleSum w A ≤ a).card *
    ((M.powersetCard k).filter fun A => sampleSum w A ≤ b).card ≤
    (Finset.univ.filter fun A => sampleSum w A < t).card := by
  let X := (L.powersetCard j).filter fun A => sampleSum w A ≤ a
  let Y := (M.powersetCard k).filter fun A => sampleSum w A ≤ b
  have info {z : Sample n × Sample n} (hz : z ∈ X ×ˢ Y) :
      z.1 ⊆ L ∧ z.2 ⊆ M ∧ sampleSum w z.1 ≤ a ∧ sampleSum w z.2 ≤ b := by
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3,h4⟩ := Finset.mem_filter.mp hy
    exact ⟨(Finset.mem_powersetCard.mp h1).1,(Finset.mem_powersetCard.mp h3).1,h2,h4⟩
  have inv {z : Sample n × Sample n} (hz : z ∈ X ×ˢ Y) :
      ((z.1 ∪ z.2) ∩ L,(z.1 ∪ z.2) ∩ M) = z := by
    obtain ⟨hx,hy,_⟩ := info hz
    apply Prod.ext
    · change (z.1 ∪ z.2) ∩ L = z.1
      ext i
      simp only [Finset.mem_union,Finset.mem_inter]
      exact ⟨fun h => h.1.resolve_right (fun h' => Finset.disjoint_left.mp hd h.2 (hy h')),
        fun h => ⟨Or.inl h,hx h⟩⟩
    · change (z.1 ∪ z.2) ∩ M = z.2
      ext i
      simp only [Finset.mem_union,Finset.mem_inter]
      exact ⟨fun h => h.1.resolve_left (fun h' => Finset.disjoint_left.mp hd (hx h') h.2),
        fun h => ⟨Or.inr h,hy h⟩⟩
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun z : Sample n × Sample n => z.1 ∪ z.2)
  · intro z hz
    obtain ⟨hx,hy,h1,h2⟩ := info hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change sampleSum w (z.1 ∪ z.2) < t
    unfold sampleSum at *
    rw [Finset.sum_union (hd.mono hx hy)]
    exact (add_le_add h1 h2).trans_lt ht
  · intro z hz v hv he
    change z.1 ∪ z.2 = v.1 ∪ v.2 at he
    have hh := inv hz
    rw [he,inv hv] at hh
    exact hh.symm

end NearCube
