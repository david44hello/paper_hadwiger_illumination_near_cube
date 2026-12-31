-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PatchData
public import NearCube.RowMass
public import NearCube.MassBudget

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K X : Set (Euc n)} {w : Word n} {i j : Fin n}
  {G : Finset (Word n)} {p : Word n → Euc n} {γ β η q : ℝ} {f : Coords n}

private lemma patch_rows_zero (hn : 1 ≤ n) (a : Fin n → Coords n)
    (ha : ∀ i, a i i = 1 ∧ offNorm i (a i) < 1)
    (x : Euc n) (hx : ∀ i, form (a i) x = 0) : x = 0 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin n => |x j|) hne
  have hsum : (∑ j ∈ Finset.univ.erase i, a i j * x j) + x i = 0 := by
    have hxi := hx i
    rw [form_apply] at hxi
    simpa only [(ha i).1, one_mul] using
      (Finset.sum_erase_add Finset.univ (fun j => a i j * x j)
        (Finset.mem_univ i)).trans hxi
  have hoff : (∑ j ∈ Finset.univ.erase i, a i j * x j) = -x i := by
    linarith only [hsum]
  have hle : |x i| ≤ offNorm i (a i) * |x i| := by
    calc
      |x i| = |∑ j ∈ Finset.univ.erase i, a i j * x j| := by
        rw [hoff, abs_neg]
      _ ≤ ∑ j ∈ Finset.univ.erase i, |a i j * x j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ offNorm i (a i) * |x i| := by
        unfold offNorm
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (hmax j (Finset.mem_univ j)) (abs_nonneg _)
  have hz : |x i| ≤ 0 := by
    apply le_of_not_gt
    intro hi
    have hlt := mul_lt_mul_of_pos_right (ha i).2 hi
    rw [one_mul] at hlt
    exact (not_lt_of_ge hle) hlt
  ext j
  change x j = 0
  exact abs_eq_zero.mp
    (le_antisymm ((hmax j (Finset.mem_univ j)).trans hz) (abs_nonneg _))

private def patchLinear (a : Fin n → Coords n) (c : Coords n) :
    Euc n →ₗ[ℝ] Euc n where
  toFun x := WithLp.toLp 2 (fun i => c i * form (a i) x)
  map_add' x y := by
    ext i
    change c i * form (a i) (x + y) =
      c i * form (a i) x + c i * form (a i) y
    rw [map_add, mul_add]
  map_smul' s x := by
    ext i
    change c i * form (a i) (s • x) = s * (c i * form (a i) x)
    rw [map_smul, smul_eq_mul, mul_left_comm]

private lemma patchLinear_injective (hn : 1 ≤ n) (a : Fin n → Coords n)
    (c : Coords n) (ha : ∀ i, a i i = 1 ∧ offNorm i (a i) < 1)
    (hc : ∀ i, 0 < c i) : Function.Injective (patchLinear a c) := by
  intro x y hxy
  apply sub_eq_zero.mp
  have hz : patchLinear a c (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  apply patch_rows_zero hn a ha
  intro i
  have hi := congrArg (fun z : Euc n => z i) hz
  change c i * form (a i) (x - y) = 0 at hi
  exact (mul_eq_zero.mp hi).resolve_left (hc i).ne'

private def patchShift (e : Euc n ≃ₗ[ℝ] Euc n) (z : Euc n) :
    Euc n ≃ᵃ[ℝ] Euc n where
  toFun x := e x + z
  invFun y := e.symm (y - z)
  left_inv x := by simp
  right_inv y := by simp
  linear := e
  map_vadd' x y := by
    simp [vadd_eq_add, add_assoc]

private lemma patch_affine_rows (hn : 1 ≤ n) (a : Fin n → Coords n)
    (c b : Coords n) (ha : ∀ i, a i i = 1 ∧ offNorm i (a i) < 1)
    (hc : ∀ i, 0 < c i) :
    ∃ F : Euc n ≃ᵃ[ℝ] Euc n,
      ∀ (x : Euc n) (i : Fin n), F x i = c i * form (a i) x + b i := by
  let L := patchLinear a c
  have hinj : Function.Injective L := patchLinear_injective hn a c ha hc
  have hsurj : Function.Surjective L :=
    LinearMap.injective_iff_surjective.mp hinj
  let e : Euc n ≃ₗ[ℝ] Euc n := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  refine ⟨patchShift e (WithLp.toLp 2 b), ?_⟩
  intro x i
  rfl

private lemma patch_row_width (h : IsConvexBody K) (hfi : f i = 1)
    {l r : Euc n} (hl : ∀ x ∈ K, form f l ≤ form f x)
    (hr : ∀ x ∈ K, form f x ≤ form f r) :
    0 < form f r - form f l := by
  let u : Euc n := WithLp.toLp 2
    (fun j : Fin n => if j = i then (1 : ℝ) else 0)
  have hu : form f u = 1 := by
    rw [form_apply]
    change (∑ j : Fin n, f j * (if j = i then (1 : ℝ) else 0)) = 1
    simp [mul_ite, hfi]
  have hne : u ≠ 0 := by
    intro he
    rw [he, map_zero] at hu
    exact zero_ne_one hu
  obtain ⟨z, hz⟩ := h.interior_nonempty
  obtain ⟨_, t, ht, hy⟩ := illuminates_of_mem_interior hne hz
  have hlo := hl z (interior_subset hz)
  have hhi := hr (z + t • u) (interior_subset hy)
  rw [map_add, map_smul, hu, smul_eq_mul, mul_one] at hhi
  linarith only [hlo, hhi, ht]

private lemma patch_normalize_row (h : IsConvexBody K)
    (hp : nearPoints K G p γ) (hfi : f i = 1)
    (hgap : ∀ w ∈ pairs G i, ∀ x ∈ K, ∀ y ∈ K,
      form f x - form f y ≤ rowGap p i w f) :
    ∃ c b : ℝ, 0 < c ∧
      (∀ x ∈ K, |c * form f x + b| ≤ 1) ∧
      ∀ w ∈ G, flipAt w i ∈ G →
        c * form f (p w) + b = signedVertex w i := by
  have hcont : Continuous (form f) := (form f).continuous_of_finiteDimensional
  obtain ⟨l, hl, hmin⟩ :=
    h.isCompact.exists_isMinOn h.nonempty hcont.continuousOn
  obtain ⟨r, hr, hmax⟩ :=
    h.isCompact.exists_isMaxOn h.nonempty hcont.continuousOn
  have hlo : ∀ x ∈ K, form f l ≤ form f x := fun _ hx => hmin hx
  have hhi : ∀ x ∈ K, form f x ≤ form f r := fun _ hx => hmax hx
  have hw := patch_row_width h hfi hlo hhi
  let c : ℝ := 2 / (form f r - form f l)
  let b : ℝ := 1 - c * form f r
  have hc : 0 < c := div_pos (by norm_num) hw
  have heq : c * form f r - c * form f l = 2 := by
    rw [← mul_sub]
    exact div_mul_cancel₀ _ hw.ne'
  have hright : c * form f r + b = 1 := by
    unfold b
    ring
  have hleft : c * form f l + b = -1 := by
    unfold b
    linarith only [heq]
  have hend : ∀ w ∈ pairs G i,
      c * form f (p w) + b = 1 ∧
      c * form f (p (flipAt w i)) + b = -1 := by
    intro w hw
    obtain ⟨hwG, _, hw'G⟩ := pair_mem hw
    have hu := hhi (p w) (hp w hwG).1
    have hv := hlo (p (flipAt w i)) (hp (flipAt w i) hw'G).1
    have hd := hgap w hw r hr l hl
    unfold rowGap at hd
    have hplus : form f (p w) = form f r := by
      linarith only [hu, hv, hd]
    have hminus : form f (p (flipAt w i)) = form f l := by
      linarith only [hu, hv, hd]
    rw [hplus, hminus]
    exact ⟨hright, hleft⟩
  refine ⟨c, b, hc, ?_, ?_⟩
  · intro x hx
    have hxlo := mul_le_mul_of_nonneg_left (hlo x hx) hc.le
    have hxhi := mul_le_mul_of_nonneg_left (hhi x hx) hc.le
    exact abs_le.mpr
      ⟨by linarith only [hxlo, hleft], by linarith only [hxhi, hright]⟩
  · intro w hw hw'
    change c * form f (p w) + b = (if w i then (1 : ℝ) else -1)
    cases hi : w i with
    | true =>
      have hm : w ∈ pairs G i :=
        Finset.mem_filter.mpr ⟨hw, hi, hw'⟩
      simpa using (hend w hm).1
    | false =>
      have hm : flipAt w i ∈ pairs G i := by
        refine Finset.mem_filter.mpr ⟨hw', ?_, ?_⟩
        · simp [flipAt, hi]
        · rw [flip_twice]
          exact hw
      have he := (hend (flipAt w i) hm).2
      rw [flip_twice] at he
      simpa using he

theorem patch_affine (hn : 1 ≤ n) (h : IsConvexBody K)
    {T : Finset (Word n)} (hT : T ⊆ G) (ht : ∀ w ∈ T, ∀ i, flipAt w i ∈ G)
    (hp : nearPoints K G p γ)
    (hr : ∀ i : Fin n, ∃ f : Coords n, f i = 1 ∧ offNorm i f < 1 ∧
      ∀ w ∈ pairs G i, ∀ x ∈ K, ∀ y ∈ K, form f x - form f y ≤ rowGap p i w f) :
    denseImage K Tᶜ.card := by
  choose a ha using hr
  have hrows := fun i : Fin n =>
    patch_normalize_row h hp (ha i).1 (ha i).2.2
  choose c b hcb using hrows
  obtain ⟨F, hF⟩ := patch_affine_rows hn a c b
    (fun i => ⟨(ha i).1, (ha i).2.1⟩) (fun i => (hcb i).1)
  refine ⟨F, ?_, Finset.card_le_card ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    intro i
    change |F x i - (0 : ℝ)| ≤ 1
    rw [sub_zero, hF]
    exact (hcb i).2.1 x hx
  · intro w hw
    apply Finset.mem_compl.mpr
    intro hwT
    apply (Finset.mem_filter.mp hw).2
    refine ⟨p w, (hp w (hT hwT)).1, ?_⟩
    ext i
    rw [hF]
    exact (hcb i).2.2 w (hT hwT) (ht w hwT i)

end NearCube
