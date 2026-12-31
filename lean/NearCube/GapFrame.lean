-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PrismCube
public import NearCube.CubeChange
public import NearCube.Examples
public import NearCube.MeshData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

theorem split_box (z : Euc (n+m)) (r : ℝ) :
    z ∈ box 0 r ↔ ((cubeSplit n m) z).1 ∈ box 0 r ∧ ((cubeSplit n m) z).2 ∈ box 0 r := by
  let e : Fin n ⊕ Fin m ≃ Fin (n+m) := finSumFinEquiv
  constructor
  · intro hz
    exact ⟨fun i => hz (e (.inl i)),fun i => hz (e (.inr i))⟩
  rintro ⟨h1,h2⟩ i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j with
  | inl j => exact h1 j
  | inr j => exact h2 j

theorem gap_frame (e : Euc n ≃ᵃ[ℝ] Euc n) (m : ℕ) :
    ∃ f : Euc (n+m) ≃ᵃ[ℝ] Euc n × Euc m,
      f '' Q (n+m) = (e '' unitCube n) ×ˢ Q m ∧
      f '' box 0 (2/3) ⊆ (e '' unitCube n) ×ˢ box 0 (2/3) := by
  obtain ⟨G,hG,_⟩ := cube_change n
  let E := G.symm.trans e
  have he (x : Euc n) : E x ∈ e '' unitCube n ↔ x ∈ Q n := by
    change e (G.symm x) ∈ e '' unitCube n ↔ x ∈ Q n
    rw [e.injective.mem_set_image,← hG]
    exact (G.injective.mem_set_image (s := unitCube n) (a := G.symm x)).symm.trans (by rw [G.apply_symm_apply])
  let f := (cubeSplit n m).toAffineEquiv.trans (E.prodCongr (AffineEquiv.refl ℝ (Euc m)))
  refine ⟨f,?_,?_⟩
  · ext y
    obtain ⟨x,rfl⟩ := f.surjective y
    rw [f.injective.mem_set_image]
    change x ∈ box 0 1 ↔ E ((cubeSplit n m) x).1 ∈ e '' unitCube n ∧
      ((cubeSplit n m) x).2 ∈ Q m
    rw [he]
    exact split_box x 1
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨h1,h2⟩ := (split_box x (2/3)).mp hx
  exact ⟨(he _).mpr (box_zero_mono (by norm_num : (2:ℝ)/3 ≤ 1) _ h1),h2⟩

end NearCube
