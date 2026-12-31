-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.TrimLight
public import NearCube.CapProduct
public import NearCube.LightShare

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n r j : ℕ} {w : Fin n → ℝ} {μ δ q p u : ℝ} {P L : Sample n}

theorem trim_event (h : CapLayer n r p δ u) (hw : RareCap n r δ q w)
    (hO : 4*r*(n-(P \ L).card) ≤ n)
    (hu : μ ≤ 1) (hμ : sampleSum w P = P.card * μ)
    (hv : 4*(r:ℝ)*squareSum (fun i => w i-μ) P ≤ P.card)
    (hL : 0 < L.card) (hl : L.card*u ≤ 2048*q)
    (hc : δ/4 < u * sampleSum (fun i => 1-w i) L)
    (hj : 1 ≤ j) (hj' : 2*j ≤ r) (hm : 65536*q ≤ j*δ) :
    L.card.choose j * n.choose (r+1-j) ≤ j * weightCount w (r+δ) := by
  let k := r+1-j
  let O := P \ L
  have hk : k ≤ r := by unfold k; omega
  have hr := h.hr
  have hn := h.hn
  have hk' : 4*k*(n-O.card) ≤ n :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)).trans hO
  have hsub : O ⊆ P := Finset.sdiff_subset
  have hs := Finset.card_le_card hsub
  obtain ⟨_,hp,hr'⟩ := trim_degree h hO
  change 2*r ≤ O.card at hr'
  have he : 4*(k:ℝ)*squareSum (fun i => w i-μ) P ≤ P.card := by
    apply le_trans _ hv
    have h0 : 0 ≤ squareSum (fun i => w i-μ) P := Finset.sum_nonneg fun _ _ => sq_nonneg _
    gcongr
  have h1 := layer_many (by omega) (by omega) hk' hsub (hp.trans_le hs)
    (by omega) hμ hu he
  have h2 : 8 * L.card ≤ (j:ℝ) * sampleSum (fun i => 1-w i) L := by
    apply le_of_mul_le_mul_left _ h.hu
    linarith only [mul_le_mul_of_nonneg_left hc.le (Nat.cast_nonneg j),hl,hm]
  have h3 := light_share L w hw.nonneg hL hj h2
  rw [Finset.card_powersetCard] at h3
  have h4 : (j:ℝ)-4 + ((k:ℝ)+1) < (r:ℝ)+δ := by
    have he' : (j:ℝ)+k = (r:ℝ)+1 := by exact_mod_cast (show j+k = r+1 by unfold k; omega)
    linarith [h.hδ]
  have hd : Disjoint L O := Finset.disjoint_left.mpr fun i hi h' => (Finset.mem_sdiff.mp h').2 hi
  have h5 := cap_product L O hd w h4 j k
  change _ ≤ weightCount w (r+δ) at h5
  nlinarith only [Nat.mul_le_mul h3 h1,Nat.mul_le_mul_left j h5,
    Nat.zero_le (j*weightCount w (r+δ))]

end NearCube
