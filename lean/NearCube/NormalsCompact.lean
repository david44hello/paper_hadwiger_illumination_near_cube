-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.EdgeData
public import NearCube.CenterBounds
public import NearCube.Balance

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {r ε A : ℝ} {K : Set (Euc n)} {w : Word n} {x y p z : Euc n} {i j : Fin n}

private lemma normals_compact {X : Set (Euc n)} (K : Set (Euc n)) (hX : IsCompact X) :
    IsCompact (normals K X) := by
  have hs : IsCompact {a : Coords n | ‖a‖ = 1} := by
    simpa only [Metric.sphere, dist_zero_right] using
      (isCompact_sphere (0 : Coords n) 1)
  let S : Set (Coords n × Euc n) :=
    {q | ∀ y ∈ K, form q.1 y ≤ form q.1 q.2}
  have hS : IsClosed S := by
    simp only [S, Set.setOf_forall, form_apply]
    refine isClosed_iInter fun y => isClosed_iInter fun _ => ?_
    apply isClosed_le <;> fun_prop
  have heq : normals K X =
      Prod.fst '' (({a : Coords n | ‖a‖ = 1} ×ˢ X) ∩ S) := by
    ext a
    constructor
    · rintro ⟨ha, x, hx, h⟩
      exact ⟨(a, x), ⟨⟨ha, hx⟩, h⟩, rfl⟩
    · rintro ⟨⟨b, x⟩, ⟨⟨hb, hx⟩, h⟩, rfl⟩
      exact ⟨hb, x, hx, h⟩
  rw [heq]
  exact ((hs.prod hX).inter_right hS).image continuous_fst

private def combinations (S : Set (Coords n)) (k : ℕ) : Set (Coords n) :=
  (fun q : (Fin k → ℝ) × (Fin k → S) =>
    ∑ i, q.1 i • (q.2 i : Coords n)) ''
      ({u : Fin k → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1} ×ˢ Set.univ)

private lemma combinations_compact {S : Set (Coords n)} (hS : IsCompact S) (k : ℕ) :
    IsCompact (combinations S k) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hw : IsCompact {u : Fin k → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1} := by
    have heq : {u : Fin k → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1} =
        Set.Icc (0 : Fin k → ℝ) (fun _ => 1) ∩
          {u : Fin k → ℝ | ∑ i, u i = 1} := by
      ext u
      constructor
      · rintro ⟨hu, hsum⟩
        refine ⟨⟨hu, ?_⟩, hsum⟩
        intro i
        exact le_trans
          (Finset.single_le_sum (f := u) (fun j _ => hu j) (Finset.mem_univ i))
          hsum.le
      · rintro ⟨⟨hu, _⟩, hsum⟩
        exact ⟨hu, hsum⟩
    rw [heq]
    have hc : IsClosed {u : Fin k → ℝ | ∑ i, u i = 1} := by
      apply isClosed_eq <;> fun_prop
    exact isCompact_Icc.inter_right hc
  unfold combinations
  apply (hw.prod (isCompact_univ : IsCompact (Set.univ : Set (Fin k → S)))).image
  fun_prop

private lemma shorten_weights {ι : Type} [Fintype ι] (u : ι → ℝ) (f : ι → Coords n)
    (hu : ∀ i, 0 ≤ u i) (hone : ∑ i, u i = 1)
    (hbig : Module.finrank ℝ (Coords n × ℝ) < Fintype.card ι) :
    ∃ (v : ι → ℝ) (j : ι), v j = 0 ∧ (∀ i, 0 ≤ v i) ∧
      ∑ i, v i = 1 ∧ ∑ i, v i • f i = ∑ i, u i • f i := by
  have hdep : ¬ LinearIndependent ℝ (fun i => (f i, (1 : ℝ))) := by
    intro hi
    exact (not_le_of_gt hbig) hi.fintype_card_le_finrank
  obtain ⟨c, hc, j, hj⟩ :
      ∃ c : ι → ℝ, (∑ i, c i • (f i, (1 : ℝ))) = 0 ∧ ∃ j, c j ≠ 0 := by
    by_contra h
    apply hdep
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    by_contra hj
    exact h ⟨c, hc, j, hj⟩
  have hc1 : ∑ i, c i • f i = 0 := by
    have h := congrArg (LinearMap.fst ℝ (Coords n) ℝ) hc
    rw [map_sum, map_zero] at h
    exact h
  have hc2 : ∑ i, c i = 0 := by
    have h := congrArg (LinearMap.snd ℝ (Coords n) ℝ) hc
    rw [map_sum, map_zero] at h
    change (∑ i, c i * (1 : ℝ)) = 0 at h
    simpa only [mul_one] using h
  have hpos : ∃ i, 0 < c i := by
    by_contra! h
    have hlt : ∑ i, c i < ∑ _i : ι, (0 : ℝ) :=
      Finset.sum_lt_sum (fun i _ => h i)
        ⟨j, Finset.mem_univ _, lt_of_le_of_ne (h j) hj⟩
    simpa [hc2] using hlt
  let t := Finset.univ.filter (fun i => 0 < c i)
  have ht : t.Nonempty := by
    obtain ⟨i, hi⟩ := hpos
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨k, hk, hmin⟩ := t.exists_min_image (fun i => u i / c i) ht
  have hkpos : 0 < c k := (Finset.mem_filter.mp hk).2
  let r := u k / c k
  have hr : 0 ≤ r := div_nonneg (hu k) hkpos.le
  refine ⟨fun i => u i - r * c i, k, ?_, ?_, ?_, ?_⟩
  · exact sub_eq_zero.mpr (div_mul_cancel₀ (u k) hkpos.ne').symm
  · intro i
    apply sub_nonneg.mpr
    by_cases hi : 0 < c i
    · exact (le_div_iff₀ hi).mp
        (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_gt hi)).trans (hu i)
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc2, mul_zero, sub_zero, hone]
  · simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      hc1, smul_zero, sub_zero]

private def boundedCombinations (S : Set (Coords n)) : Set (Coords n) :=
  ⋃ k : Fin (Module.finrank ℝ (Coords n × ℝ) + 1), combinations S k.val

private lemma mem_boundedCombinations (S : Set (Coords n)) (m : ℕ) :
    ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ m →
      ∀ (u : ι → ℝ) (f : ι → S), (∀ i, 0 ≤ u i) → (∑ i, u i = 1) →
        (∑ i, u i • (f i : Coords n)) ∈ boundedCombinations S := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro ι inst hcard u f hu hone
    by_cases h : Fintype.card ι ≤ Module.finrank ℝ (Coords n × ℝ)
    · let e := (Fintype.equivFin ι).symm
      unfold boundedCombinations
      refine Set.mem_iUnion.mpr ⟨⟨Fintype.card ι, Nat.lt_succ_of_le h⟩, ?_⟩
      unfold combinations
      refine ⟨(fun i => u (e i), fun i => f (e i)),
        ⟨⟨fun i => hu (e i), ?_⟩, Set.mem_univ _⟩, ?_⟩
      · exact (e.sum_comp u).trans hone
      · exact e.sum_comp (fun i => u i • (f i : Coords n))
    · obtain ⟨v, j, hj, hv, hvone, hveq⟩ :=
        shorten_weights u (fun i => (f i : Coords n)) hu hone (lt_of_not_ge h)
      let s := Finset.univ.erase j
      have hs : Fintype.card ↥s < Fintype.card ι := by
        rw [Fintype.card_coe]
        exact Finset.card_erase_lt_of_mem (Finset.mem_univ j)
      have hsum {M : Type} [AddCommMonoid M] (g : ι → M) (hg : g j = 0) :
          (∑ i : ↥s, g i.val) = ∑ i, g i := by
        change (∑ i ∈ s.attach, g i.val) = ∑ i, g i
        rw [Finset.sum_attach]
        simpa only [s, hg, add_zero] using
          (Finset.sum_erase_add Finset.univ g (Finset.mem_univ j))
      have hval : (∑ i : ↥s, v i.val • (f i.val : Coords n)) =
          ∑ i, u i • (f i : Coords n) :=
        (hsum (fun i => v i • (f i : Coords n)) (by simp [hj])).trans hveq
      rw [← hval]
      exact ih (Fintype.card ↥s) (lt_of_lt_of_le hs hcard)
        (ι := ↥s) le_rfl (fun i => v i.val) (fun i => f i.val)
        (fun i => hv i.val) ((hsum v hj).trans hvone)

private lemma convexHull_eq_boundedCombinations (S : Set (Coords n)) :
    convexHull ℝ S = boundedCombinations S := by
  apply Set.Subset.antisymm
  · apply convexHull_min
    · intro a ha
      simpa using
        (mem_boundedCombinations S (Fintype.card Unit) (ι := Unit) le_rfl
          (fun _ => 1) (fun _ => (⟨a, ha⟩ : S)) (fun _ => zero_le_one) (by simp))
    · intro x hx y hy a b ha hb hab
      unfold boundedCombinations at hx hy
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hy
      unfold combinations at hk hl
      rcases hk with ⟨⟨u, f⟩, ⟨⟨hu, huone⟩, _⟩, rfl⟩
      rcases hl with ⟨⟨v, g⟩, ⟨⟨hv, hvone⟩, _⟩, rfl⟩
      change (∑ i, u i) = 1 at huone
      change (∑ i, v i) = 1 at hvone
      let c : Fin k.val ⊕ Fin l.val → ℝ :=
        Sum.elim (fun i => a * u i) (fun i => b * v i)
      let p : Fin k.val ⊕ Fin l.val → S := Sum.elim f g
      have hc : ∀ i, 0 ≤ c i := by
        rintro (i | i)
        · exact mul_nonneg ha (hu i)
        · exact mul_nonneg hb (hv i)
      have hcone : ∑ i, c i = 1 := by
        simp [c, Fintype.sum_sum_type, ← Finset.mul_sum, huone, hvone, hab]
      have hm := mem_boundedCombinations S
        (Fintype.card (Fin k.val ⊕ Fin l.val))
        (ι := Fin k.val ⊕ Fin l.val) le_rfl c p hc hcone
      simpa [c, p, Fintype.sum_sum_type, mul_smul, Finset.smul_sum] using hm
  · intro x hx
    unfold boundedCombinations at hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    unfold combinations at hk
    rcases hk with ⟨⟨u, f⟩, ⟨⟨hu, hone⟩, _⟩, rfl⟩
    exact (convex_convexHull ℝ S).sum_mem (fun i _ => hu i) hone
      (fun i _ => subset_convexHull ℝ S (f i).property)

private lemma compact_convexHull_coords {S : Set (Coords n)} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  rw [convexHull_eq_boundedCombinations]
  unfold boundedCombinations
  exact isCompact_iUnion fun k => combinations_compact hS k.val

theorem normal_hull_compact {X : Set (Euc n)} (K : Set (Euc n)) (hX : IsCompact X) :
    IsCompact (convexHull ℝ (normals K X)) := by
  exact compact_convexHull_coords (normals_compact K hX)

end NearCube
