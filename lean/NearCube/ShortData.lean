-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ShortBalance
public import NearCube.ShortReserve
public import NearCube.RandomChoice

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

def shortLayer (m s : ℕ) : Finset (Finset (Fin m)) := Finset.univ.powersetCard s

def shortGood (b : Word m) (H : Finset (Fin m)) (u : Fin m → ℝ) (s : ℕ)
    (D : Finset (Word m)) (v : Word m) : Finset (Finset (Fin m)) :=
  (shortLayer m s).filter fun A => A ∩ H ∈ balancedChoices H (H.card/2) u ∧
    v ∈ freeWords (freeCube b (A ∩ H)) D

def shortProduct (H : Finset (Fin m)) (a s : ℕ) (u : Fin m → ℝ) :=
  (balancedChoices H a u) ×ˢ (Hᶜ.powersetCard (s-a))

def shortMap (m : ℕ) (p : Finset (Fin m) × Finset (Fin m)) := p.1 ∪ p.2

theorem short_parts {p : Finset (Fin m) × Finset (Fin m)} {u : Fin m → ℝ}
    (hp : p ∈ shortProduct H a s u) :
    shortMap m p ∩ H = p.1 ∧ shortMap m p ∩ Hᶜ = p.2 := by
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
  have ha := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).1
  have hb := (Finset.mem_powersetCard.mp h2).1
  constructor
  · ext i
    rw [shortMap,Finset.mem_inter,Finset.mem_union]
    exact ⟨fun h => h.1.resolve_right fun hi => (Finset.mem_compl.mp (hb hi)) h.2,
      fun hi => ⟨Or.inl hi,ha hi⟩⟩
  ext i
  rw [shortMap,Finset.mem_inter,Finset.mem_union]
  exact ⟨fun h => h.1.resolve_left fun hi => (Finset.mem_compl.mp h.2) (ha hi),
    fun hi => ⟨Or.inr hi,hb hi⟩⟩

theorem short_candidates {u : Fin m → ℝ} (ha : a ≤ s) :
    let R := (shortProduct H a s u).image (shortMap m)
    R.card = (balancedChoices H a u).card * (m-H.card).choose (s-a) ∧
    ∀ A ∈ R, A ∈ shortLayer m s ∧ A ∩ H ∈ balancedChoices H a u := by
  have hi : Set.InjOn (shortMap m) (shortProduct H a s u : Set _) := by
    intro p hp q hq he
    exact Prod.ext ((short_parts hp).1.symm.trans (by rw [he,(short_parts hq).1]))
      ((short_parts hp).2.symm.trans (by rw [he,(short_parts hq).2]))
  dsimp only
  constructor
  · rw [Finset.card_image_of_injOn hi,shortProduct,Finset.card_product,Finset.card_powersetCard,
      Finset.card_compl,Fintype.card_fin]
  intro A hA
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
  obtain ⟨h3,hc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1
  obtain ⟨h4,hd⟩ := Finset.mem_powersetCard.mp h2
  have hdis : Disjoint p.1 p.2 :=
    Finset.disjoint_left.mpr fun i h h' => (Finset.mem_compl.mp (h4 h')) (h3 h)
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,by rwa [(short_parts hp).1]⟩
  rw [shortMap,Finset.card_union_of_disjoint hdis,hc,hd,Nat.add_sub_of_le ha]

end NearCube
