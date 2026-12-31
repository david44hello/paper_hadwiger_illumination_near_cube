-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TrialRatio
public import NearCube.FiveGlobal
public import NearCube.FiveShift
public import NearCube.FiveMaximum
public import NearCube.FiveSquare
public import NearCube.FiveSwap
public import NearCube.ThreeK

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ}

/-- Second obstruction in Theorem 17.4. -/
theorem square_obstruction : obstructed 5 2 := by
  apply trial_obstruction (by decide) (by decide)
  intro D hd hit
  have h := trial_tight (by decide : 2*2 < 5) hit
  have hp (v) := five_maximum (five_weights hd h v)
  obtain ⟨he,hc⟩ := five_global (fun v => (hp v).1) (five_shift hd h hit)
  choose a e ha using fun v => (hp v).2 (he v)
  have hs := five_swap ha hc
  let v : Word 5 := fun _ => false
  have hne := (ha v).1
  obtain ⟨w,hw,hh⟩ := trial_center hit {a v,e v} (by simp [hne]) v
  exact hh.not_ge (five_square ha hs v w hw)

/-- Exact threshold among dimensions at least five for square contacts. -/
theorem square_threshold (hm : 5 ≤ m) :
    (∃ V : Finset (Euc m), V.card = 2^m ∧ universal (faceFamily m 2) V) ↔ 6 ≤ m := by
  constructor
  · rintro ⟨V,hv,h⟩
    by_contra! he
    have hm' : m = 5 := by omega
    subst m
    exact no_universal_of_obstructed square_obstruction V hv.le h
  · intro h
    rcases h.eq_or_lt with h6 | h6
    · subst m
      obtain ⟨ε,hu,hc⟩ := (three_k_parity (by decide : 2 ≤ 2)
        (by decide : 6 = 3*2) (0 : Fin 6)).exists
      exact ⟨_,hc,hu⟩
    exact ⟨_,diagonal_card m,diagonal_universal (by decide) h6⟩

end NearCube
