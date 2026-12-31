-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.MeshData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F G : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y : Fin m → Mesh N} {w u : Word m} {S : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {P : Word m → ℝ} {c : Bool} {r t T ε η β : ℝ}

def nearLaw (F : Set (Euc m)) (P : Word m → ℝ) (ε : ℝ) : Prop :=
  ∃ e : Word m → ℝ, (∀ w, 0 ≤ e w) ∧ (∑ w, P w * e w) ≤ ε ∧
    ∀ w, ∃ x ∈ F, ∀ i, |x i - signedVertex w i| ≤ e w

theorem near_law_convex (hk : Convex ℝ K) (P : Word m → ℝ) (ε : ℝ) :
    Convex ℝ {p | nearLaw (sliceAt K p) P ε} := by
  intro p hp q hq a b ha hb hab
  obtain ⟨e,hen,he,he'⟩ := hp
  obtain ⟨f,hfn,hf,hf'⟩ := hq
  refine ⟨fun w => a*e w + b*f w,fun w => add_nonneg (mul_nonneg ha (hen _))
    (mul_nonneg hb (hfn _)),?_,?_⟩
  · simp only [mul_add,mul_left_comm (P _) a,mul_left_comm (P _) b,
      Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left he ha) (mul_le_mul_of_nonneg_left hf hb)).trans_eq
      (by rw [← add_mul,hab,one_mul])
  intro w
  obtain ⟨x,hx,h1⟩ := he' w
  obtain ⟨y,hy,h2⟩ := hf' w
  refine ⟨a • x + b • y,hk (show (p,x) ∈ K from hx) (show (q,y) ∈ K from hy) ha hb hab,?_⟩
  intro i
  change |a*x i + b*y i - signedVertex w i| ≤ _
  rw [show a*x i + b*y i - signedVertex w i =
      a*(x i - signedVertex w i) + b*(y i - signedVertex w i) by
        linear_combination signedVertex w i * hab]
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_left (h1 i) ha) (mul_le_mul_of_nonneg_left (h2 i) hb)

theorem coord_sum {ι : Type} (I : Finset ι) (a : ι → ℝ) (x : ι → Euc m) (i : Fin m) :
    (∑ j ∈ I, a j • x j : Euc m) i = ∑ j ∈ I, a j * x j i := by
  let f : Euc m →ₗ[ℝ] ℝ := ⟨⟨fun x => x i,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  change f (∑ j ∈ I, a j • x j) = _
  rw [map_sum]
  rfl

end NearCube
