-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.GapHull
public import NearCube.GapRigid
public import NearCube.GapDistance

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

/-- Theorem 12.3. The parametrization by e runs through all parallelotopes,
including the point base. The coordinate test in farBases is equivalent
to the distance test by far_distance. -/
theorem robust_gap (ha : alphaStar < α) (hu : α < 1) :
    ∃ δ T : ℝ, 0 < δ ∧ δ < T ∧ T < 1 ∧
      ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, ∀ e : Euc n ≃ᵃ[ℝ] Euc n,
      ∀ K : Set (Euc n × Euc m), IsConvexBody K →
      (e '' unitCube n) ×ˢ scaledCore m α δ ⊆ K → K ⊆ (e '' unitCube n) ×ˢ Q m →
      illuminationNumber K + ((farBases e K T).card+1)/2 ≤ 2^(n+m) ∧
      illuminationNumber K ≤ 2^(n+m) ∧
      (illuminationNumber K = 2^(n+m) ↔ productParallelotope K) := by
  obtain ⟨g⟩ := gap_data ha hu
  let T := g.ε/4
  have ht : 0 < T := div_pos g.epos (by norm_num)
  have ht' : T ≤ 1/3 := by unfold T;linarith [g.esmall]
  refine ⟨T/20,T,by linarith,by linarith,by linarith,?_⟩
  filter_upwards [g.ready] with m hm
  intro n e K hk hi ho
  have hdim : 0 < m := by have := hm.size;omega
  have hb := gap_affine hm ht le_rfl e hk hi ho
  refine ⟨hb,by omega,?_,product_full hdim⟩
  intro he
  have h0 : (farBases e K T).card = 0 := by omega
  exact product_rigid hdim e hk (gap_inner_product ht ht' e hk h0) ho he

end NearCube
