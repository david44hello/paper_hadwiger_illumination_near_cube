-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TrapUpper
public import NearCube.TrapLower
public import NearCube.NormPoints

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K X : Set (Euc n)} {w : Word n} {i j : Fin n}
  {G : Finset (Word n)} {p : Word n → Euc n} {γ β η q : ℝ} {f : Coords n}

/-- Choose a row of least cost and, for this one row, a pair of least separation. -/
theorem common_row (ho : K ⊆ Q n) (hn : normsRows G i β) (hp : nearPoints K G p γ)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (he : 0 ≤ η) (hq : q < 1)
    (hgap : η < β*(1-γ/2)-γ/2)
    (hb : ∀ w ∈ pairs G i, ∃ X : Set (Euc n), trapped X p i w η q ∧
      ∃ b : Balance K X i, offNorm i b.row ≤ q) :
    ∃ f : Coords n, f i = 1 ∧ offNorm i f < 1 ∧
      ∀ w ∈ pairs G i, ∀ x ∈ K, ∀ y ∈ K, form f x - form f y ≤ rowGap p i w f := by
  obtain ⟨v,hv,_⟩ := hn 0 rfl
  let S := ↥(pairs G i)
  haveI : Nonempty S := ⟨⟨v,hv⟩⟩
  choose X ht using (fun w : S => hb w.val w.property)
  choose b hq' using (fun w : S => (ht w).2)
  obtain ⟨s,_,hs⟩ := Finset.exists_min_image Finset.univ
    (fun w : S => (b w).cost) Finset.univ_nonempty
  let f := (b s).row
  obtain ⟨hf,_,hw⟩ := balance_row (b s)
  obtain ⟨u,hu,hu'⟩ := Finset.exists_min_image (pairs G i)
    (fun w => rowGap p i w f) ⟨v,hv⟩
  let t : S := ⟨u,hu⟩
  have low := trap_lower (b t) hp hf hw hu' (norm_points ho hn hp hg hg')
  have up := trap_upper (b t) (ht t).1 he hf (hq' s)
  have hmin := hs t (Finset.mem_univ _)
  change (b s).cost ≤ (b t).cost at hmin
  change (b t).cost ≤ rowGap p i u f + η/2 * (b t).residue f at up
  have hr : 0 ≤ (b t).residue f := by
    unfold Balance.residue offNorm
    positivity
  have hz : (b t).residue f = 0 := by
    by_contra hne
    have hp' := mul_lt_mul_of_pos_right hgap (lt_of_le_of_ne hr (Ne.symm hne))
    change 2 * rowGap p i u f + (β*(1-γ/2)-γ/2)*(b t).residue f ≤
      (b t).cost + (b s).cost at low
    linarith only [hp', up, low, hmin]
  rw [hz,mul_zero,add_zero] at up
  refine ⟨f,hf,(hq' s).trans_lt hq,?_⟩
  intro w hw' x hx y hy
  exact (hw x hx y hy).trans (hmin.trans (up.trans (hu' w hw')))

end NearCube
