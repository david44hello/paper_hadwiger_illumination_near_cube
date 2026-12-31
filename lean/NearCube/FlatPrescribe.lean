-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FlatPoint

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m : ℕ} {S A T : Finset (Word m)} {r : Word m → Coords m}
  {v w u : Word m} {i j : Fin m} {x z d : Euc m} {t : ℝ} {a : Coords m}

theorem prescribed_small (hm : 3 ≤ m) (T : Finset (Word m)) (v : Word m) (i : Fin m) :
    0 < prescribedRadii T v i ∧ prescribedRadii T v i ≤ 1/4 := by
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  unfold prescribedRadii
  split
  · refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < (4:ℝ)*m)).mpr ?_⟩
    linarith
  norm_num

theorem prescribed_cuts (hm : 3 ≤ m) (S T : Finset (Word m)) :
    cutRadii S (prescribedRadii T) := by
  constructor
  · exact fun v _ i => ⟨(prescribed_small hm T v i).1,
      (prescribed_small hm T v i).2.trans (by norm_num)⟩
  intro v _ i _
  linarith [(prescribed_small hm T v i).2,(prescribed_small hm T (flipAt v i) i).2]

theorem prescribe_bad (hm : 3 ≤ m) (hs : ∀ v ∈ T, ∀ i, flipAt v i ∈ S)
    (ht : oneNeighbor T) : cutBad S (prescribedRadii T) = T := by
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  ext v
  constructor
  · intro hv
    by_contra hn
    apply (Finset.mem_filter.mp hv).2.2
    refine ⟨fun _ => 1, fun _ => zero_lt_one,fun i => ?_⟩
    have hh : (4:ℝ) < ∑ _j ∈ Finset.univ.erase i, (4:ℝ) := by
      rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      have h : (2:ℝ) ≤ ((m-1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m-1 by omega)
      linarith
    have he : (1:ℝ) / prescribedRadii T (flipAt v i) i = 4 := by
      norm_num [prescribedRadii,flip_twice,hn]
    unfold cutRow
    rw [he]
    refine hh.trans_le (Finset.sum_le_sum fun j _ => ?_)
    obtain ⟨h1,h2⟩ := prescribed_small hm T (flipAt v i) j
    rw [le_div_iff₀ h1]; linarith
  intro hv
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs v hv,?_⟩
  rintro ⟨a,ha,hrow⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ a
    (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨⟨0,by omega⟩,Finset.mem_univ _⟩)
  have hle : (∑ j ∈ Finset.univ.erase i, a j / prescribedRadii T (flipAt v i) j) ≤
      a i / prescribedRadii T (flipAt v i) i := by
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, (a i * 4) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : flipAt (flipAt v i) j ∉ T := by
          intro h
          exact (Finset.mem_erase.mp hj).1 (ht _ j i h (by rw [flip_twice]; exact hv))
        have hh := hi j (Finset.mem_univ _)
        rw [prescribedRadii,if_neg hj']
        linarith
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul,prescribedRadii,flip_twice,if_pos hv,one_div,div_inv_eq_mul]
        have hh : ((m-1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
        nlinarith [mul_le_mul_of_nonneg_right hh (ha i).le]
  exact (hrow i).not_ge hle

theorem prescribed_contacts (hm : 3 ≤ m) (S T : Finset (Word m))
    (v : Word m) (i : Fin m) (ht : t ∈ Set.Icc (1/4:ℝ) (3/4)) :
    cutPoint v i t ∈ cutBody S (prescribedRadii T) := by
  apply cut_segment (prescribed_cuts hm S T) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · exact fun _ => (prescribed_small hm T v i).2.trans ht.1
  intro _
  linarith [ht.2,(prescribed_small hm T (flipAt v i) i).2]

end NearCube
