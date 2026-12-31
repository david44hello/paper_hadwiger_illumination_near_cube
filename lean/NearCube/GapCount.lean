-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.GapFamily
public import NearCube.PerfectPaired
public import NearCube.SavingBase

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

variable {g : GapData α} {χ : Word n → Bool} {P : Word n → GridCenters m}
  {b : Word n} {U : Set (Euc m)}

def gapCredit (K : Set (Euc n × Euc m)) (T : ℝ) (χ : Word n → Bool) :=
  Finset.univ.filter fun b => (gapMissing K T χ b).Nonempty

def gapOmissions (P : Word n → GridCenters m) : Finset (Word n × Word m) :=
  Finset.univ.filter fun bv => bv.2 ∈ (P bv.1).omitted

theorem gap_fiber (P : Word n → GridCenters m) (b : Word n) :
    fiberOmissions (gapOmissions P) b = (P b).omitted := by
  ext; simp [fiberOmissions,gapOmissions]

theorem GapFamily.credit (f : GapFamily g K T χ P) :
    (gapOmissions P).card = (gapCredit K T χ).card := by
  rw [← fiber_sum,gapCredit,Finset.card_filter]
  exact Finset.sum_congr rfl fun b _ => by rw [gap_fiber]; exact (f.chosen b).2.2.2.1

theorem gap_color_choice (K : Set (Euc n × Euc m)) (T : ℝ) :
    ∃ χ, alternatingParity χ ∧
      ((farBases (AffineEquiv.refl ℝ (Euc n)) K T).card+1)/2 ≤ (gapCredit K T χ).card := by
  let χ : Word n → Bool := oddWord
  let ψ : Word n → Bool := fun b => !(χ b)
  have hs : farBases (AffineEquiv.refl ℝ (Euc n)) K T ⊆ gapCredit K T χ ∪ gapCredit K T ψ := by
    intro b hb
    obtain ⟨w,hw⟩ := (Finset.mem_filter.mp hb).2
    change w ∈ farWords (sliceAt K (cubeCorner b)) T at hw
    by_cases he : oddWord w = χ b
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,
        in_parity.mpr ⟨hw,he⟩⟩)
    have he' : oddWord w = ψ b := by
      unfold ψ
      cases h1 : oddWord w <;> cases h2 : χ b <;> simp [h1,h2] at he ⊢
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,
      in_parity.mpr ⟨hw,he'⟩⟩)
  have h := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  rcases le_total (gapCredit K T χ).card (gapCredit K T ψ).card with h1|h1
  · exact ⟨ψ,fun b i => by simp [ψ,χ],by omega⟩
  exact ⟨χ,odd_flip,by omega⟩

end NearCube
