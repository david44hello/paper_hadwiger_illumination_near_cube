-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {α : Type} [Fintype α] {m : ℕ} {T : ℝ}
  {X Y : Fin m → α} {P e : Fin m → α → ℝ}

def takePrefix (k : ℕ) (X Y : Fin m → α) : Fin m → α :=
  fun i => if i.val < k then Y i else X i

def swapPrefix (k : ℕ) : Equiv.Perm ((Fin m → α) × (Fin m → α)) :=
  let H := fun p : (Fin m → α) × (Fin m → α) => (takePrefix k p.1 p.2,takePrefix k p.2 p.1)
  have h : Function.Involutive H := by
    rintro ⟨X,Y⟩
    apply Prod.ext <;> funext i <;> by_cases h : i.val < k <;> simp [H,takePrefix,h]
  h.toPerm

def arrayMass (P : Fin m → α → ℝ) (X : Fin m → α) := ∏ i, P i (X i)

theorem swap_prefix_mass (P : Fin m → α → ℝ) (k : ℕ) (X Y : Fin m → α) :
    arrayMass P (takePrefix k X Y) * arrayMass P (takePrefix k Y X) =
      arrayMass P X * arrayMass P Y := by
  unfold arrayMass
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i.val < k <;> simp [takePrefix,h,mul_comm]

def arrayCost (e : Fin m → α → ℝ) (X : Fin m → α) := ∑ i, e i (X i)

theorem prefix_step (i : Fin m) (hx : 0 ≤ e i (X i)) (hy : e i (Y i) ≤ 1) :
    arrayCost e (takePrefix (i.val+1) X Y) ≤ arrayCost e (takePrefix i.val X Y) + 1 := by
  unfold arrayCost
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => e j (takePrefix i.val X Y j)) (Finset.mem_univ i)]
  have he (j) (h : j ∈ Finset.univ.erase i) :
      e j (takePrefix (i.val+1) X Y j) = e j (takePrefix i.val X Y j) := by
    have hn := (Finset.mem_erase.mp h).1
    have hh : j.val < i.val+1 ↔ j.val < i.val := by omega
    simp [takePrefix,hh]
  rw [Finset.sum_congr rfl he]
  simp only [takePrefix,Nat.lt_succ_self,ite_true,lt_self_iff_false,ite_false]
  linarith

theorem prefix_cross (hx : arrayCost e X ≤ T) (hy : T < arrayCost e Y)
    (h1 : ∀ i, 0 ≤ e i (X i)) (h2 : ∀ i, e i (Y i) ≤ 1) :
    ∃ i : Fin m, T-1 < arrayCost e (takePrefix i.val X Y) ∧
      arrayCost e (takePrefix i.val X Y) ≤ T := by
  by_contra! hn
  have h (k : ℕ) (hk : k ≤ m) : arrayCost e (takePrefix k X Y) ≤ T := by
    induction k with
    | zero => rw [show takePrefix 0 X Y = X by funext i; simp [takePrefix]]; exact hx
    | succ k ih =>
      let i : Fin m := ⟨k,hk⟩
      have ht := ih (by omega)
      have hh : arrayCost e (takePrefix k X Y) ≤ T-1 := le_of_not_gt fun hh => (hn i hh).not_ge ht
      exact (prefix_step i (h1 i) (h2 i)).trans (by change arrayCost e (takePrefix k X Y) + 1 ≤ T; linarith)
  have he : takePrefix m X Y = Y := by funext i; simp [takePrefix,i.isLt]
  exact hy.not_ge (by rw [← he]; exact h m (le_refl _))

end NearCube
