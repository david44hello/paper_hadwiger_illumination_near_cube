-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Examples
public import NearCube.Ordinary
public import NearCube.UniversalCore

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {a : ℝ} {x : Euc m} {D : Finset (Euc m)}

theorem trunc_interior (hx : ∀ i, |x i| < 1) (hs : ∑ i, |x i| < a*m) :
    x ∈ interior (truncated m a) := by
  have ho : IsOpen {x : Euc m | ∑ i, |x i| < a*m} := isOpen_lt (by fun_prop) continuous_const
  have hh : x ∈ interior (Q m) := strict_box_mem_interior (fun i => by simpa using hx i)
  change x ∈ interior (Q m ∩ {x : Euc m | ∑ i, |x i| ≤ a*m})
  rw [interior_inter]
  exact ⟨hh,interior_maximal (show {x : Euc m | ∑ i, |x i| < a*m} ⊆
    {x : Euc m | ∑ i, |x i| ≤ a*m} from fun z h => (show ∑ i, |z i| < a*m from h).le) ho hs⟩

theorem trunc_strict (hm : 0 < m) (ha : 0 < a) (hx : x ∈ interior (truncated m a)) :
    (∀ i, |x i| < 1) ∧ ∑ i, |x i| < a*m := by
  have ht : Continuous (fun t : ℝ => t • x) := by fun_prop
  have h : ∀ᶠ t : ℝ in 𝓝[>] 1, t • x ∈ interior (truncated m a) :=
    mem_nhdsWithin_of_mem_nhds (ht.continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (by simpa using hx)))
  obtain ⟨t,ht',hp⟩ := (h.and self_mem_nhdsWithin).exists
  change 1 < t at hp
  have ht0 := zero_lt_one.trans hp
  obtain ⟨h1,h2⟩ := interior_subset ht'
  constructor
  · intro i
    have hh := h1 i
    change |t * x i - 0| ≤ 1 at hh
    rw [sub_zero,abs_mul,abs_of_pos ht0] at hh
    exact lt_of_mul_lt_mul_left (by linarith : t * |x i| < t * 1) ht0.le
  have hh : t * ∑ i, |x i| ≤ a*m := by
    rw [Finset.mul_sum]
    simpa [abs_mul,abs_of_pos ht0] using h2
  exact lt_of_mul_lt_mul_left (hh.trans_lt (lt_mul_of_one_lt_left (by positivity) hp)) ht0.le

theorem trunc_body (hm : 0 < m) (ha : 0 < a) :
    IsConvexBody (truncated m a) ∧ (0 : Euc m) ∈ interior (truncated m a) := by
  have hz : (0 : Euc m) ∈ interior (truncated m a) :=
    trunc_interior (by simp) (by simp; positivity)
  refine ⟨⟨?_,(outer_body m).isCompact.inter_right
    (isClosed_le (by fun_prop : Continuous fun x : Euc m => ∑ i, |x i|) continuous_const),
    ⟨0,hz⟩⟩,hz⟩
  intro x hx y hy p q hp hq he
  refine ⟨(outer_body m).convex hx.1 hy.1 hp hq he,?_⟩
  calc
    _ ≤ ∑ i, (p * |x i| + q * |y i|) := by
      refine Finset.sum_le_sum fun i _ => ?_
      change |p*x i + q*y i| ≤ _
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hq])
    _ ≤ p * (a*m) + q * (a*m) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hx.2 hp) (mul_le_mul_of_nonneg_left hy.2 hq)
    _ = a*m := by rw [← add_mul,he,one_mul]

theorem trunc_lists_iff (hm : 0 < m) (ha : 0 < a) (hd : 0 ∉ D) :
    truncLists m a D ↔ IlluminatesSet (truncated m a) D (Q m) :=
  universal_core_iff hm (trunc_body hm ha).1 (trunc_body hm ha).2 (outer_body m)
    (fun _ h => h.1) hd

end NearCube
