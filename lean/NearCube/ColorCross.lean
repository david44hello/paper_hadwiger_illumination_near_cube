-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m j a b s : ℕ} {w u : Word m} {i k : Fin m}
  {X I D : Type} {r t ε : ℝ}

theorem cross_integer {P : ℕ → Prop} {J : ℕ} (h0 : ¬ P 0) (hJ : P J) :
    ∃ j : ℕ, j+1 ≤ J ∧ ¬ P j ∧ P (j+1) := by
  have h : ∃ n, P n := ⟨J,hJ⟩
  have h' := Nat.find_spec h
  have h'' := Nat.find_min' h hJ
  cases e : Nat.find h with
  | zero => exact (h0 (e ▸ h')).elim
  | succ j =>
    exact ⟨j,by omega,Nat.find_min h (by omega),e ▸ h'⟩

theorem pack_cross {q : ℝ} (hq : 0 < q) (hq' : q < 1) (ht : 1 < t) :
    ∃ J : ℕ, ∀ n x : ℝ, 0 < x → x ≤ n → n ≤ 2*x →
      ∃ j ≤ J, n ≤ q*(x*t^j) ∧ q/t*(x*t^j) ≤ n := by
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (2/q) ht
  have hJ' := (div_lt_iff₀' hq).mp hJ
  refine ⟨J,?_⟩
  intro n x hx hn hn'
  obtain ⟨j,hj,hf,hl⟩ := cross_integer (P := fun j => n ≤ q*(x*t^j)) (J := J)
    (by simp only [pow_zero,mul_one]; nlinarith)
    (by nlinarith [mul_le_mul_of_nonneg_right hJ'.le hx.le])
  refine ⟨j+1,hj,hl,?_⟩
  have ht0 : 0 < t := by linarith
  rw [show q/t*(x*t^(j+1)) = q*(x*t^j) by rw [pow_succ];field_simp]
  exact le_of_not_ge hf

theorem cover_cross {q : ℝ} (hq : 1 < q) (ht : 0 < t) (ht' : t < 1) :
    ∃ J : ℕ, ∀ n x : ℝ, 0 < x → n ≤ x → x ≤ 2*n →
      ∃ j ≤ J, q*(x*t^j) ≤ n ∧ n ≤ q/t*(x*t^j) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨J,hJ⟩ := exists_pow_lt_of_lt_one (by positivity : (0:ℝ) < (1/2)/q) ht'
  have hJ' := (lt_div_iff₀' hq0).mp hJ
  refine ⟨J,?_⟩
  intro n x hx hn hn'
  obtain ⟨j,hj,hf,hl⟩ := cross_integer (P := fun j => q*(x*t^j) ≤ n) (J := J)
    (by simp only [pow_zero,mul_one]; nlinarith)
    (by nlinarith [mul_le_mul_of_nonneg_right hJ'.le hx.le])
  refine ⟨j+1,hj,hl,?_⟩
  rw [show q/t*(x*t^(j+1)) = q*(x*t^j) by rw [pow_succ];field_simp]
  exact le_of_not_ge hf

end NearCube
