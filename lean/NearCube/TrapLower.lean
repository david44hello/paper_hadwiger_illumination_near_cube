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

private lemma trap_form_sub (a f : Coords n) (s : ℝ) (x : Euc n) :
    form (fun l => a l - s * f l) x = form a x - s * form f x := by
  simp only [form_apply, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

private lemma trap_signed_bound {s t a b x y d H : ℝ}
    (hx : d ≤ H - s * x) (hy : d ≤ H - s * y)
    (hgap : t ≤ x - y) (ha : a ≤ y) (hb : x ≤ b) :
    max s 0 * (t + a) + max (-s) 0 * (t - b) + d ≤ H := by
  rcases le_total 0 s with hs | hs
  · rw [max_eq_left hs, max_eq_right (neg_nonpos.mpr hs), zero_mul, add_zero]
    have ht : t + a ≤ x := by linarith only [hgap, ha]
    linarith only [hx, mul_le_mul_of_nonneg_left ht hs]
  · have hs' : 0 ≤ -s := neg_nonneg.mpr hs
    rw [max_eq_right hs, max_eq_left hs', zero_mul, zero_add]
    have ht : t - b ≤ -y := by linarith only [hgap, hb]
    linarith only [hy, mul_le_mul_of_nonneg_left ht hs']

theorem trap_lower (b : Balance K X i) (hp : nearPoints K G p γ)
    {c L t : ℝ} (hf : f i = 1) (hw : ∀ x ∈ K, ∀ y ∈ K, form f x - form f y ≤ L)
    (hm : ∀ v ∈ pairs G i, t ≤ rowGap p i v f)
    (hn : ∀ u : Coords n, u i = 0 → ∃ v ∈ pairs G i, c*offNorm i u ≤ form u (p v) ∧
      c*offNorm i u ≤ form u (p (flipAt v i))) :
    2*t + c*b.residue f ≤ b.cost + L := by
  obtain ⟨v₀, hv₀, _⟩ := hn 0 rfl
  have hG : G.Nonempty := ⟨v₀, (pair_mem hv₀).1⟩
  obtain ⟨lo, hlo, hmin⟩ :=
    Finset.exists_min_image G (fun v => form f (p v)) hG
  obtain ⟨hi, hhi, hmax⟩ :=
    Finset.exists_max_image G (fun v => form f (p v)) hG
  have hterm (k : Fin b.size) :
      max (b.cov k i) 0 * (t + form f (p lo)) +
      max (-b.cov k i) 0 * (t - form f (p hi)) +
      c * offNorm i (fun l => b.cov k l - b.cov k i * f l) ≤
        form (b.cov k) (b.pts k) := by
    let u : Coords n := fun l => b.cov k l - b.cov k i * f l
    have hu : u i = 0 := by simp [u, hf]
    obtain ⟨v, hv, hvp, hvm⟩ := hn u hu
    obtain ⟨hvG, _, hvfG⟩ := pair_mem hv
    have htest (a : Word n) (ha : a ∈ G)
        (h : c * offNorm i u ≤ form u (p a)) :
        c * offNorm i u ≤
          form (b.cov k) (b.pts k) - b.cov k i * form f (p a) := by
      calc
        c * offNorm i u ≤ form u (p a) := h
        _ = form (b.cov k) (p a) - b.cov k i * form f (p a) :=
          trap_form_sub (b.cov k) f (b.cov k i) (p a)
        _ ≤ form (b.cov k) (b.pts k) - b.cov k i * form f (p a) :=
          sub_le_sub (b.support k (p a) (hp a ha).1) le_rfl
    have hgap := hm v hv
    unfold rowGap at hgap
    exact trap_signed_bound (htest v hvG hvp) (htest (flipAt v i) hvfG hvm)
      hgap (hmin (flipAt v i) hvfG) (hmax v hvG)
  have htotal :
      (t + form f (p lo)) + (t - form f (p hi)) + c * b.residue f ≤ b.cost := by
    calc
      _ = (∑ k, max (b.cov k i) 0) * (t + form f (p lo)) +
          (∑ k, max (-b.cov k i) 0) * (t - form f (p hi)) +
          c * b.residue f := by
            rw [b.positive, b.negative, one_mul, one_mul]
      _ ≤ b.cost := by
        unfold Balance.residue Balance.cost
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ => hterm k
  have hwidth := hw (p hi) (hp hi hhi).1 (p lo) (hp lo hlo).1
  linarith only [htotal, hwidth]

end NearCube
