-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeSpecial
public import NearCube.ColorLimit

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m h a q k : ℕ} {S U : Finset (Word m)} {F : Set (Euc m)}
  {G : Finset (Word m) → Prop}

theorem finite_coding (hm : 3 ≤ m) (hg : CodingFamily G a) : finiteCoding G a :=
  ⟨edge_attained hm hg,hg.exampleBody,(edge_sandwich hm hg).1,(edge_sandwich hm hg).2.1,
    edge_exact hm hg,edge_zero_correction hm hg⟩

/-- The finite conclusions of Theorem 23.2, including the two one-parameter maxima. -/
theorem coding_sandwich (hm : 3 ≤ m) :
    (∀ h a, (∃ S : Finset (Word m), codePair m h a S) ↔ a ≤ 2^(m-1) ∧ a ≤ h ∧ h ≤ 2*a) ∧
    (∀ h a, a ≤ 2^(m-1) → a ≤ h → h ≤ 2*a → finiteCoding (codePair m h a) a) ∧
    (∀ a, a ≤ 2^(m-1) → finiteCoding (codeAlpha m a) a) ∧
    (∀ h, h ≤ 2^m → finiteCoding (codeCount m h) ((h+1)/2)) ∧
    (∀ G : Finset (Word m) → Prop,
      G = allMissing m ∨ G = oneMissing m ∨ (∃ c, G = codeParity m c) →
      finiteCoding G (2^(m-1)) ∧
        (∀ k : ℕ, m = 2^k → edgeMaximum G = 2^(m-1) + 2^(m-1)/m ∧ m ∣ (2:ℕ)^(m-1))) := by
  refine ⟨admissible_pairs (by omega : 1 ≤ m),
    fun _ _ ha hh hu => finite_coding hm (family_pair hm ha hh hu),
    fun _ ha => finite_coding hm (family_alpha hm ha),
    fun _ hh => finite_coding hm (family_count hm hh),?_⟩
  intro G h
  have hg : CodingFamily G (2^(m-1)) := by
    rcases h with rfl|rfl|⟨c,rfl⟩
    · exact family_all hm
    · exact family_one hm
    exact family_parity hm _
  exact ⟨finite_coding hm hg,fun _ => full_power hm hg⟩

/-- Uniform conclusions of Theorem 23.2 using Proposition 26.3. -/
theorem coding_asymptotic {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
    (∀ h a, a ≤ 2^(m-1) → a ≤ h → h ≤ 2*a → relativeCorrection (codePair m h a) a ε) ∧
    (∀ a, a ≤ 2^(m-1) → relativeCorrection (codeAlpha m a) a ε) ∧
    (∀ h, h ≤ 2^m → relativeCorrection (codeCount m h) ((h+1)/2) ε) ∧
    (∀ G : Finset (Word m) → Prop,
      G = allMissing m ∨ G = oneMissing m ∨ (∃ c, G = codeParity m c) →
      |(edgeMaximum G:ℝ) - (2:ℝ)^(m-1) - (2:ℝ)^(m-1)/m| ≤ ε * ((2:ℝ)^(m-1)/m)) := by
  filter_upwards [edge_uniform binary_density he,full_uniform binary_density he,eventually_ge_atTop 3] with m hs hf hm
  refine ⟨fun _ _ ha hh hu => hs _ _ (family_pair hm ha hh hu),
    fun _ ha => hs _ _ (family_alpha hm ha),fun _ hh => hs _ _ (family_count hm hh),?_⟩
  intro G h
  apply hf
  rcases h with rfl|rfl|⟨c,rfl⟩
  · exact family_all hm
  · exact family_one hm
  exact family_parity hm _

end NearCube
