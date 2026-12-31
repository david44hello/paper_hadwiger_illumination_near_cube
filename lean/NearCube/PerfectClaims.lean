-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PerfectLift
public import NearCube.PerfectSharp

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n l : ℕ} {K : Set (Euc n × Euc m)} {F : Set (Euc m)}
  {p : Euc n} {z : Euc m} {b : Word n} {v u : Word m}
  {D : Word n → Finset (Euc m)} {χ : Word n → Bool}

theorem edge_limit_of_parity (hm : 3 ≤ m) {b : Bool} (hu : parityLimit m b l) :
    edgeLimit m b l :=
  ⟨fun _ _ hF hc hb => limit_illumination hF (hu _ _ hF hc hb),
    fun _ _ e _ hk => parity_lift hm hu e hk⟩

theorem alternating_product (hF : openBody F) (h : absent F = Finset.univ) (n : ℕ) :
    alternatingFibers (unitCube n ×ˢ F) (AffineEquiv.refl ℝ (Euc n)) false := by
  refine ⟨(witness_unitCube_isConvexBody n).1.prod hF.1,
    fun p hp => ⟨⟨p.1,hp.1,rfl⟩,hF.2.1 hp.2⟩,oddWord,odd_flip,?_⟩
  intro b
  have hs : sliceAt (unitCube n ×ˢ F) (cubeCorner b) = F := by
    ext z; exact ⟨fun hz => hz.2,fun hz => ⟨cubeCorner_mem_unitCube b,hz⟩⟩
  change meetsOpenEdges (sliceAt (unitCube n ×ˢ F) (cubeCorner b)) ∧ _
  simp only [AffineEquiv.refl_apply,hs,h]
  exact ⟨hF.2.2,Finset.subset_univ _,by simp⟩

theorem sharp_perfect {k : ℕ} (hk : 2 ≤ k) (h : m+1 = 2^k)
    (hu : edgeLimit m false (2^(m-1)+2^(m-1)/(m+1))) :
    sharpEdges m (2^(m-1)+2^(m-1)/(m+1)) := by
  obtain ⟨P,hp⟩ := perfect_exists h
  obtain ⟨hm,ho⟩ := mersenne_size hk h
  obtain ⟨⟨F,hF,h1,h2⟩,hc⟩ := sharp_code_bodies hm ho hp rfl
  refine ⟨hc,F,hF,h1,h2,?_⟩
  intro n hn
  have ha := alternating_product hF.1 h1 n
  exact ⟨ha,le_antisymm (hu.2 n hn _ _ ha) (by rw [← h2]; exact cube_product_lower hn hF.1.1)⟩

/-- Theorem 23.3, arbitrary dimensions one below a power of two.
The two choices of the Boolean flag give the ordinary and improved bounds. -/
theorem perfect_general_bounds {k : ℕ} (hk : 2 ≤ k) (h : m+1 = 2^k) (b : Bool) :
    edgeLimit m b (perfectLimit m b) :=
  edge_limit_of_parity (mersenne_size hk h).1
    (fun _ _ hF hc hb => perfect_general hk h hF hc b hb)

end NearCube
