-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FiveData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

private lemma near_zero {x y : ℝ} (h : 2 ≤ 5*(x+y)) : nearTest x y = 0 :=
  if_neg h.not_gt

private lemma mixed_zero {x y : ℝ} (h : 2 ≤ 8*x+5*y) : mixedTest x y = 0 :=
  if_neg h.not_gt

private lemma near_one (x y : ℝ) : nearTest x y ≤ 1 := by
  unfold nearTest; split <;> decide

private lemma mixed_one (x y : ℝ) : mixedTest x y ≤ 1 := by
  unfold mixedTest; split <;> decide

set_option maxHeartbeats 1000000 in
theorem five_local {a b c d e : ℝ} (h : sortedFive a b c d e) :
    nearTen a b c d e + mixFive a b c d e ≤ 10 ∧
    (10 ≤ nearTen a b c d e + mixFive a b c d e → equalityFive a b c d e) := by
  rcases h with ⟨ha,hab,hbc,hcd,hde,hs,ht⟩
  have nab := near_one a b
  have nac := near_one a c
  have nad := near_one a d
  have nae := near_one a e
  have nbc := near_one b c
  have nbd := near_one b d
  have nbe := near_one b e
  have ncd := near_one c d
  have nce := near_one c e
  have nde := near_one d e
  have mab := mixed_one a b
  have mac := mixed_one a c
  have mad := mixed_one a d
  have mae := mixed_one a e
  have mba := mixed_one b a
  unfold nearTen mixFive
  by_cases h1 : 8*a+5*e < 2
  · have hh : 2 ≤ 5*(b+c) := by linarith
    have zbc : nearTest b c = 0 := near_zero (by linarith)
    have zbd : nearTest b d = 0 := near_zero (by linarith)
    have zbe : nearTest b e = 0 := near_zero (by linarith)
    have zcd : nearTest c d = 0 := near_zero (by linarith)
    have zce : nearTest c e = 0 := near_zero (by linarith)
    have zde : nearTest d e = 0 := near_zero (by linarith)
    constructor
    · omega
    · intro h; exfalso; omega
  have ma : mixedTest a e = 0 := mixed_zero (not_lt.mp h1)
  have h7 : nearTen a b c d e ≤ 7 := by
    unfold nearTen
    by_cases h2 : 5*(c+d) < 2
    · have hae : 2 ≤ 5*(a+e) := by linarith
      have zae : nearTest a e = 0 := near_zero (by linarith)
      have zbe : nearTest b e = 0 := near_zero (by linarith)
      have zce : nearTest c e = 0 := near_zero (by linarith)
      have zde : nearTest d e = 0 := near_zero (by linarith)
      omega
    have zcd : nearTest c d = 0 := near_zero (by linarith)
    have zce : nearTest c e = 0 := near_zero (by linarith)
    have zde : nearTest d e = 0 := near_zero (by linarith)
    omega
  unfold nearTen at h7
  by_cases h3 : 8*a+5*c < 2
  swap
  · have mc : mixedTest a c = 0 := mixed_zero (not_lt.mp h3)
    have md : mixedTest a d = 0 := mixed_zero (by linarith)
    constructor
    · omega
    · intro h; exfalso; omega
  by_cases h4 : 8*b+5*a < 2
  swap
  · have mb : mixedTest b a = 0 := mixed_zero (not_lt.mp h4)
    have h6 : nearTen a b c d e ≤ 6 := by
      unfold nearTen
      by_cases h2 : 5*(c+d) < 2
      · have hae : 2 ≤ 5*(a+e) := by linarith
        have zae : nearTest a e = 0 := near_zero (by linarith)
        have zbe : nearTest b e = 0 := near_zero (by linarith)
        have zce : nearTest c e = 0 := near_zero (by linarith)
        have zde : nearTest d e = 0 := near_zero (by linarith)
        omega
      have zbe : nearTest b e = 0 := near_zero (by linarith)
      have zcd : nearTest c d = 0 := near_zero (by linarith)
      have zce : nearTest c e = 0 := near_zero (by linarith)
      have zde : nearTest d e = 0 := near_zero (by linarith)
      omega
    unfold nearTen at h6
    constructor
    · omega
    · intro h; exfalso; omega
  have zbe : nearTest b e = 0 := near_zero (by linarith)
  have zcd : nearTest c d = 0 := near_zero (by linarith)
  have zce : nearTest c e = 0 := near_zero (by linarith)
  have zde : nearTest d e = 0 := near_zero (by linarith)
  constructor
  · omega
  intro h
  have hn : nearTest b c = 1 := by omega
  have hl : 5*(b+c) < 2 := by
    by_contra! he
    rw [near_zero he] at hn
    contradiction
  exact ⟨by linarith,by omega,by omega,by omega,by omega,by omega,by omega,by omega,hn,by omega⟩

end NearCube
