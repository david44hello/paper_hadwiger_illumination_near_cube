-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.CapZero

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private theorem card_le_layers (n s : ℕ) :
    (Finset.univ.filter fun A : Finset (Fin n) => A.card ≤ s).card =
      hammingVolume n s := by
  have h :
      (Finset.univ.filter fun A : Finset (Fin n) => A.card ≤ s) =
        (Finset.range (s + 1)).biUnion
          (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin n))) := by
    ext A
    simp [Finset.mem_powersetCard, Nat.lt_succ_iff]
  rw [h, Finset.card_biUnion]
  · simp [Finset.card_powersetCard, hammingVolume]
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr ?_
    intro A ha hb
    exact hab ((Finset.mem_powersetCard.mp ha).2.symm.trans
      (Finset.mem_powersetCard.mp hb).2)

theorem hamming_layers {n : ℕ} (w : Word n) (s : ℕ) :
    (Finset.univ.filter fun v : Word n => hammingDist v w ≤ s).card = hammingVolume n s := by
  let diff : Word n → Finset (Fin n) :=
    fun v => Finset.univ.filter fun i => v i ≠ w i
  let flip : Finset (Fin n) → Word n :=
    fun A i => if i ∈ A then !(w i) else w i
  have hleft (v : Word n) : flip (diff v) = v := by
    funext i
    cases hv : v i <;> cases hw : w i <;> simp [flip, diff, hv, hw]
  have hright (A : Finset (Fin n)) : diff (flip A) = A := by
    ext i
    by_cases hi : i ∈ A <;> cases hw : w i <;> simp [diff, flip, hi, hw]
  have hdist (v : Word n) : hammingDist v w = (diff v).card := by
    rfl
  calc
    _ = (Finset.univ.filter fun A : Finset (Fin n) => A.card ≤ s).card := by
      refine Finset.card_bij (fun v _ => diff v) ?_ ?_ ?_
      · intro v hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hdist v]
        exact (Finset.mem_filter.mp hv).2
      · intro v _ u _ h
        exact (hleft v).symm.trans ((congrArg flip h).trans (hleft u))
      · intro A hA
        refine ⟨flip A, ?_, hright A⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hdist, hright]
        exact (Finset.mem_filter.mp hA).2
    _ = hammingVolume n s := card_le_layers n s

end NearCube
