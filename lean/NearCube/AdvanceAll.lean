-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.BoxLit
public import NearCube.AdvancePotential

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

variable {U : Set (Euc m)} {k : ℕ}

def canAdvance (r L ε : ℝ) (F U : Set (Euc m)) : Prop :=
  ∀ x ∈ Q m, manyBits r x →
    boxLit F U x (r^2/4) ∨
    ∃ z q, q ∈ F ∧ (∀ i, |q i - z i| ≤ ε) ∧ advance r x z ∈ Q m ∧ manyBits r (advance r x z) ∧
      potential r (advance r x z) + stepDrop r L * m < potential r x

theorem advance_all (hr : 0 < r) (hu : r ≤ 0.005) (hf : Convex ℝ F)
    (hc : canAdvance r L ε F U) (hx : x ∈ Q m) (hh : manyBits r x)
    (hk : potential r x ≤ k * stepDrop r L * m) (he : ε ≤ r^2/4/2^k) :
    boxLit F U x (r^2/4/2^k) := by
  induction k generalizing x with
  | zero =>
    rcases hc x hx hh with hl|⟨z,q,_,_,hy,_,hp⟩
    · simpa using hl
    have hd := advance_drop_pos hr L
    simp only [Nat.cast_zero,zero_mul] at hk
    linarith [(potential_bounds hr hy).1,mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) m)]
  | succ k ih =>
    rcases hc x hx hh with hl|⟨z,q,hq,hq',hy,hy',hp⟩
    · exact box_lit_mono hl (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
    rw [Nat.cast_succ] at hk
    have hk' : potential r (advance r x z) ≤ k * stepDrop r L * m := by linarith
    have hr' : 2 * (r^2/4/2^(k+1)) = r^2/4/2^k := by rw [pow_succ];field_simp <;> ring
    apply box_lit_step hr hu hf hq (fun i => (hq' i).trans he) (by positivity)
    rw [hr']
    exact ih hy hy' hk' (he.trans (by rw [← hr']; linarith [show 0 ≤ r^2/4/2^(k+1) by positivity]))

theorem advance_end (hr : 0 < r) (hu : r ≤ 0.005) (hf : Convex ℝ F)
    (hc : canAdvance r L ε F U) (hx : x ∈ Q m) (hh : manyBits r x)
    (hk : 1 ≤ k * stepDrop r L) (he : ε ≤ r^2/4/2^k) :
    ∃ d ∈ U, Illuminates F (-d) x := by
  have hp : potential r x ≤ k * stepDrop r L * m :=
    (potential_bounds hr hx).2.trans (le_mul_of_one_le_left (by positivity) hk)
  exact box_lit_illuminates (advance_all hr hu hf hc hx hh hp he) (by positivity)

end NearCube
