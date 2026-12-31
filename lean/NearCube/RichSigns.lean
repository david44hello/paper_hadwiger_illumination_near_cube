-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Enclosure
public import NearCube.LayerGrowth
public import NearCube.CyclicLayer
public import NearCube.NormSigns

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)}

/-- A single omitted-label estimate gives the needed norming property for every row. -/
theorem rich_signs : ∀ᶠ n : ℕ in atTop, ∀ K : Set (Euc n),
    ((omissions K).card:ℝ) ≤ 2^((7205/10000:ℝ)*n) → rich K := by
  filter_upwards [structure_growth_strong, eventually_ge_atTop (2:ℕ)] with n h hn
  intro K hk i
  let s := (20*(n-1)-1)/100
  apply norm_signs hn i (r := s) (by unfold s; omega) _ _ cyclic_layer
  · rw [compl_compl,Nat.mul_comm]
    have hv : (1:ℕ) ≤ hammingVolume n 5 := by
      have ht := Finset.single_le_sum (f := Nat.choose n)
        (fun j _ => Nat.zero_le _) (show 0 ∈ Finset.range (5+1) by simp)
      simpa [hammingVolume] using ht
    have hv' : (1:ℝ) ≤ (hammingVolume n 5:ℝ) := by exact_mod_cast hv
    have hh : ((omissions K).card:ℝ) * (n-1:ℕ) < (Nat.choose (n-1) s : ℝ) := by
      apply lt_of_le_of_lt _ h.2
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hpow : (0:ℝ) ≤ 2^((7205/10000:ℝ)*n) := by positivity
      exact hk.trans ((show (2:ℝ)^((7205/10000:ℝ)*n) ≤
        2*2^((7205/10000:ℝ)*n) by linarith).trans
        (le_mul_of_one_le_right (by positivity) hv'))
    exact_mod_cast hh
  · have ht : 100 * s ≤ 20 * (n-1) := by unfold s; omega
    have ht' : 100 * (s:ℝ) ≤ 20 * ((n-1:ℕ):ℝ) := by exact_mod_cast ht
    linarith

theorem unit_from_dense {d : ℕ} (hd : denseImage K d)
    {E : Euc n ≃ᵃ[ℝ] Euc n} (he : E '' unitCube n = Q n)
    (hc : ∀ w, E (cubeCorner w) = signedVertex w) :
    ∃ G : Euc n ≃ᵃ[ℝ] Euc n, G '' K ⊆ unitCube n ∧ (absent (G '' K)).card ≤ d ∧
      E '' (G '' K) ⊆ Q n ∧ omissions (E '' (G '' K)) = absent (G '' K) := by
  obtain ⟨L,hL,hl⟩ := hd
  let G := L.trans E.symm
  have h : E '' (G '' K) = L '' K := by
    rw [Set.image_image]
    simp [G,AffineEquiv.trans_apply]
  have ha : omissions (E '' (G '' K)) = absent (G '' K) := by
    ext w
    simp only [omissions,absent,Finset.mem_filter, ← hc w]
    simp [E.injective.mem_set_image]
  refine ⟨G,?_,?_,by rwa [h],ha⟩
  · intro x hx
    have hx' : E x ∈ E '' unitCube n := by
      rw [he]
      exact hL (h ▸ Set.mem_image_of_mem E hx)
    exact E.injective.mem_set_image.mp hx'
  · rw [← ha,h]; exact hl

end NearCube
