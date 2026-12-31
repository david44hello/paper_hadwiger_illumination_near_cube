-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Enclosure

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

open MeasureTheory
variable {n : ℕ} {K P : Set (Euc n)}

theorem img_cancel (G : Euc n ≃ᵃ[ℝ] Euc n) (S : Set (Euc n)) :
    G.symm '' (G '' S) = S := by
  rw [Set.image_image]
  simp

theorem parallel_image (G : Euc n ≃ᵃ[ℝ] Euc n) (h : IsParallelotope P) :
    IsParallelotope (G '' P) := by
  obtain ⟨H,rfl⟩ := h
  exact ⟨H.trans G, (Set.image_image G H _).symm⟩

theorem container_pull (G : Euc n ≃ᵃ[ℝ] Euc n)
    (hvol : ∀ S : Set (Euc n), volume (G '' S) =
      ENNReal.ofReal |(frameMatrix G).det| * volume S)
    (h : uniqueContainer (G '' K) (G '' P)) : uniqueContainer K P := by
  refine ⟨fun x hx => G.injective.mem_set_image.mp (h.1 (mem_image_of_mem G hx)),?_,?_⟩
  · simpa only [img_cancel] using parallel_image G.symm h.2.1
  intro R hR hp hn
  have hne : G '' R ≠ G '' P := by
    intro he
    exact hn (by simpa only [img_cancel] using congrArg (Set.image G.symm) he)
  have ht := h.2.2 _ (Set.image_mono hR) (parallel_image G hp) hne
  rw [hvol, hvol] at ht
  by_contra! hle
  exact ht.not_ge (mul_le_mul_right hle _)

theorem container_unique (h : uniqueContainer K P) {R : Set (Euc n)}
    (h' : uniqueContainer K R) : P = R := by
  by_contra hn
  exact (h.2.2 R h'.1 h'.2.1 (Ne.symm hn)).not_ge (h'.2.2 P h.1 h.2.1 hn).le

end NearCube
