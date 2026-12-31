-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SevenFamily

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {X Y Z U V W T : Finset (Word 7)} {x y z w h : Word 7}

local infixl:65 " ⊕₇ " => wordShift

theorem seven_card_exact (hX : familySeven X) (hx : X.card = 8) : cliqueSeven X := by
  have h := (seven_far_bound hX (by omega)).2 (by omega)
  intro x h1 y h2
  apply seven_near hX h1 h2
  by_contra! hn
  exact (Finset.card_pos.mpr (show (farSeven X).Nonempty from
    ⟨x,(seven_far_row h1 h2 hn).1⟩)).ne' h

theorem seven_start : ∃ W, spaceSeven W := by
  obtain ⟨P,hp⟩ := perfect_exists (show 7+1 = (2:ℕ)^3 by decide)
  let Z := byParity P false
  have hz : Z.card = 8 := by
    have h : (7+1)*Z.card = (2:ℕ)^(7-1) :=
      perfect_parity (by decide) (by decide) hp false
    omega
  have hc := seven_card_exact (family_of_neighbor (perfect_one hp) false) hz
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (by omega : 0 < Z.card)
  exact ⟨translateSeven Z u,seven_mem.mpr (by simpa using hu),
    seven_clique_shift hc u,by rw [seven_size,hz]⟩

theorem seven_singular (hW : spaceSeven W) (hx : x ∈ W) : singularSeven x := by
  simpa using hW.2.1 x hx nullSeven hW.1

theorem seven_insert (hW : spaceSeven W) (h : ∀ y ∈ W, singularSeven (x ⊕₇ y)) : x ∈ W := by
  by_contra hn
  have hc : cliqueSeven (insert x W) := by
    intro y hy z hz
    rcases Finset.mem_insert.mp hy with h1|h1 <;> rcases Finset.mem_insert.mp hz with h2|h2
    · simp [h1,h2]
    · rw [h1]; exact h _ h2
    · rw [h2,shift_comm]; exact h _ h1
    exact hW.2.1 y h1 z h2
  have ht := seven_size_bound (family_of_clique hc).1
  rw [Finset.card_insert_of_notMem hn,hW.2.2] at ht
  omega

theorem seven_closed (hW : spaceSeven W) (hx : x ∈ W) (hy : y ∈ W) :
    x ⊕₇ y ∈ W := by
  refine seven_insert hW fun z hz =>
    seven_quadratic (seven_singular hW hx) (seven_singular hW hy) (seven_singular hW hz)
      (hW.2.1 _ hx _ hy) ⟨fun _ => hW.2.1 _ hy _ hz,fun _ => hW.2.1 _ hx _ hz⟩

theorem seven_coset_eq (hW : spaceSeven W) (hh : x ⊕₇ y ∈ W) :
    translateSeven W x = translateSeven W y := by
  ext z
  rw [seven_mem,seven_mem]
  constructor
  · intro hx
    have he := seven_closed hW hh hx
    rwa [seven_cancel] at he
  intro hy
  rw [shift_comm] at hh
  have he := seven_closed hW hh hy
  rwa [seven_cancel] at he

theorem seven_coset_common (hW : spaceSeven W) (hx : z ∈ translateSeven W x)
    (hy : z ∈ translateSeven W y) : translateSeven W x = translateSeven W y := by
  have he := seven_closed hW (seven_mem.mp hx) (seven_mem.mp hy)
  rw [seven_right] at he
  exact seven_coset_eq hW he

end NearCube
