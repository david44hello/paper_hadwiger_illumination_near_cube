-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ColorCount

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m j a b s : ℕ} {w u : Word m} {i k : Fin m}
  {X I D : Type} {r t ε : ℝ}

theorem color_pack (hb : 0 < b) (hs : (2:ℝ)^s < 3^b)
    (hm : (m:ℝ)+1 ≤ blockRatio s b * colorCount a b j) :
    (2:ℝ)^m ≤ colorCount a b j * codeSize m := by
  let R := GaloisField 3 b
  letI : Fintype R := Fintype.ofFinite R
  letI : Fintype (Projectivization R (Fin j → R)) := Fintype.ofFinite _
  have hR : Fintype.card R = 3^b := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 b hb.ne'
  have hq : blockRatio s b ≤ 1 :=
    (div_le_one (sub_pos.mpr (one_lt_pow₀ (by norm_num) hb.ne'))).mpr (by linarith)
  have hcard : m+1 ≤ Fintype.card (ColorIndex R (Fin j → R) a s) := by
    have hr := hm.trans (le_add_of_nonneg_right
      (mul_nonneg (show (0:ℝ) ≤ 2^a by positivity) (sub_nonneg.mpr hq)))
    rw [← count_shifts R hR hb] at hr
    exact_mod_cast hr
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (BitVector s) ≤ Fintype.card R by rw [bit_card,hR]; exact_mod_cast hs.le)
  have h := pack_product φ φ.injective hcard
  rw [Fintype.card_prod,bit_card,Fintype.card_fun,Fintype.card_fin,hR] at h
  unfold colorCount
  exact_mod_cast h

theorem color_cover (hb : 0 < b) (hs : (3:ℝ)^b < 2^s)
    (hm : blockRatio s b * colorCount a b j ≤ (m:ℝ)+1) :
    colorCount a b j * coverSize m ≤ (2:ℝ)^m := by
  let R := GaloisField 3 b
  letI : Fintype R := Fintype.ofFinite R
  letI : Fintype (Projectivization R (Fin j → R)) := Fintype.ofFinite _
  have hR : Fintype.card R = 3^b := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 b hb.ne'
  have hq : 1 ≤ blockRatio s b :=
    (one_le_div (sub_pos.mpr (one_lt_pow₀ (by norm_num) hb.ne'))).mpr (by linarith)
  have hcard : Fintype.card (ColorIndex R (Fin j → R) a s) ≤ m+1 := by
    have hr := (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 2^a by positivity) (sub_nonpos.mpr hq))).trans hm
    rw [← count_shifts R hR hb] at hr
    exact_mod_cast hr
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card R ≤ Fintype.card (BitVector s) by rw [bit_card,hR]; exact_mod_cast hs.le)
  have h := cover_product (Function.invFun φ) (Function.invFun_surjective φ.injective) hcard
  rw [Fintype.card_prod,bit_card,Fintype.card_fun,Fintype.card_fin,hR] at h
  unfold colorCount
  exact_mod_cast h

end NearCube
