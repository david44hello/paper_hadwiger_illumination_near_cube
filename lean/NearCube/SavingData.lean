-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ShortFinite

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {x y z : Euc m} {δ η : ℝ} {u : Fin m → ℝ}

variable {t ε γ ρ : ℝ} {F Z : Set (Euc m)}

/-- The sum available from the full-length components of a nearest sign. -/
def freeDepth (y : Euc m) (A : Finset (Fin m)) :=
  ∑ j ∈ Aᶜ, ((1:ℝ)/2 - endpointDist (y j))

def blendPoint (y z : Euc m) (ε : ℝ) := (1-ε) • y + ε • z

/-- Missing labels must be handled only over Z. At other points, membership of
the preferred label in the retained set is sufficient. -/
def savingsList (k : ℕ) (D : Finset (Word m)) (Z : Set (Euc m))
    (d : Word m → Euc m) : Prop :=
  (∀ v ∉ D, d v ≠ 0) ∧
  ∀ F ∈ faceFamily m k, ∀ z ∈ F,
  ∀ (H : Finset (Fin m)) (t : ℝ) (x y : Euc m), H.card = k →
    0 ≤ t → t ≤ 1/2 → x ∈ F → y ∈ unitCube m → z = t • x + (1-t) • y →
    (∀ i ∉ H, y i = 0 ∨ y i = 1) →
    ∀ b, nearby y b → (b ∉ D ∨ z ∈ Z) → ∃ v ∉ D, Illuminates F (d v) z

def saves (k : ℕ) (D : Finset (Word m)) : Prop :=
  ∀ Z : Set (Euc m), IsCompact Z → (∀ b ∈ D, cubeCorner b ∉ Z) →
    ∃ d, savingsList k D Z d

theorem blend_again (ht : 0 ≤ t) (ht' : t ≤ 1/2) (he : 0 ≤ ε) (he' : ε < 1)
    (hz : z = t • x + (1-t) • y) :
    ∃ t' : ℝ, 0 ≤ t' ∧ t' ≤ 1/2 ∧ z = t' • x + (1-t') • blendPoint y z ε := by
  have hp : 0 < 1-ε*t := by nlinarith
  refine ⟨(1-ε)*t/(1-ε*t),div_nonneg (mul_nonneg (sub_nonneg.mpr he'.le) ht) hp.le,
    (div_le_iff₀ hp).mpr (by nlinarith),?_⟩
  ext j
  rw [hz]
  change t*x j + (1-t)*y j = (1-ε)*t/(1-ε*t)*x j +
    (1-(1-ε)*t/(1-ε*t))*((1-ε)*y j + ε*(t*x j+(1-t)*y j))
  rw [show 1 - (1-ε)*t/(1-ε*t) = (1-t)/(1-ε*t) by field_simp [hp.ne']; ring]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,eq_div_iff hp.ne']
  ring

theorem depth_empty (y : Euc m) :
    freeDepth y ∅ = ∑ j, (1/2-endpointDist (y j)) := by simp [freeDepth]

theorem depth_remove (hy : y ∈ unitCube m) (A : Finset (Fin m)) :
    freeDepth y ∅ - A.card / 2 ≤ freeDepth y A := by
  rw [depth_empty, ← Finset.sum_add_sum_compl A]
  have h : ∑ j ∈ A, (1/2-endpointDist (y j)) ≤ (A.card:ℝ) / 2 := by
    refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)/2) fun j _ =>
      sub_le_self _ (le_min (hy j).1 (sub_nonneg.mpr (hy j).2))).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)
  unfold freeDepth
  linarith

end NearCube
