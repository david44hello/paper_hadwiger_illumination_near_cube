-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.OutwardMass
public import NearCube.Balance

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private lemma outside_vertex_sign (w : Word n) (l : Fin n) :
    signedVertex w l = 1 ∨ signedVertex w l = -1 := by
  change (if w l then (1 : ℝ) else -1) = 1 ∨
    (if w l then (1 : ℝ) else -1) = -1
  cases h : w l <;> simp

theorem positive_outside (pl : placed K z r) (hr : 2/3 ≤ r)
    {X : Set (Euc n)} (hx : X ⊆ K)
    (hdep : ∀ x ∈ X, ∀ l, l ≠ i → depth w x l ≤ 0.52)
    (a : Coords n) (ha : a ∈ normals K X) (hi : a i = 0) :
    0 < form a (signedVertex w - z) := by
  obtain ⟨hnorm, x, hxX, hs⟩ := ha
  let u : Coords n := fun l => signedVertex w l * a l
  have hne : u ≠ 0 := by
    intro hu
    have hzero : a = 0 := by
      funext l
      have hl := congrFun hu l
      change signedVertex w l * a l = 0 at hl
      change a l = 0
      rcases outside_vertex_sign w l with h | h <;> simpa [h] using hl
    simp [hzero] at hnorm
  have hui : u i = 0 := by
    simp [u, hi]
  have heq (y : Euc n) (l : Fin n) :
      depth w y l * u l = a l * (signedVertex w l - y l) := by
    change (1 - signedVertex w l * y l) * (signedVertex w l * a l) =
      a l * (signedVertex w l - y l)
    rcases outside_vertex_sign w l with h | h <;> rw [h] <;> ring
  have hsupport : ∀ y ∈ K, ∑ l, (depth w x l - depth w y l) * u l ≤ 0 := by
    intro y hy
    calc
      _ = form a y - form a x := by
        rw [form_apply, form_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro l _
        rw [sub_mul, heq x l, heq y l]
        ring
      _ ≤ 0 := sub_nonpos.mpr (hs y hy)
  calc
    0 < ∑ l, depth w z l * u l :=
      outside_positive pl hr (hx hxX) (hdep x hxX) u hne hui hsupport
    _ = form a (signedVertex w - z) := by
      rw [form_apply]
      refine Finset.sum_congr rfl ?_
      intro l _
      exact heq z l

end NearCube
