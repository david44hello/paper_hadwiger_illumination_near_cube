-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ShortMove

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {x y z : Euc m} {δ η : ℝ} {u : Fin m → ℝ}

theorem short_reaches (hk : 1 ≤ k) (hm : 2*k < m) {F : Set (Euc m)}
    (hF : F ∈ faceFamily m k) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hx : x ∈ F)
    (hz : z = t • x + (1-t) • y) (hd : 0 < δ) {d : Euc m} (hne : d ≠ 0)
    (h : y + δ • d ∈ kernelRegion m k) : Illuminates F d z := by
  have hi := core_inside hk hm hF h.1 h.2
  let c := y + δ • d
  have hp : 0 < 1-t := by linarith
  refine ⟨hne,(1-t)*δ,mul_pos hp hd,?_⟩
  rw [hz,mul_smul,add_assoc,← smul_add]
  change t • x + (1-t) • c ∈ interior F
  rw [show t • x + (1-t) • c = x + (1-t) • (c-x) by
    simp only [smul_sub,sub_smul,one_smul]; abel]
  refine Illuminates.mono hF.2.1 hx (show (0:ℝ) < 1 by norm_num) ?_ hp (by linarith)
  rw [one_smul,add_comm,sub_add_cancel]
  exact hi

theorem light_ne (hm : 1 ≤ m) (hd : 0 < δ) (v : Word m) (A : Finset (Fin m)) :
    light v A δ ≠ 0 := by
  intro h
  let i : Fin m := ⟨0,hm⟩
  have hi := congrArg (fun x : Euc m => x i) h
  change (if v i then -1 else 1)*(if i ∈ A then δ else 1) = 0 at hi
  split_ifs at hi <;> simp [hd.ne'] at hi

theorem light_word (hd : 0 < δ) (v : Word m) (A : Finset (Fin m)) :
    trialWord (light v A δ) = v := by
  funext i
  cases h : v i <;> by_cases hi : i ∈ A <;> simp [trialWord,light,h,hi,hd,hd.not_gt]

theorem short_easy (hm : 1 ≤ m) (hy : y ∈ unitCube m) (hb : nearby y b)
    (hd : 0 < δ) (hd' : δ ≤ 1)
    (h : 2*k+A.card+(activeCoords y (shortEta m)).card < m) :
    shortPoint y b A (shortEta m) δ ∈ kernelRegion m k := by
  let η := shortEta m
  let H := activeCoords y η
  let C := (A ∪ H)ᶜ
  obtain ⟨he,he',heq⟩ := short_eta hm
  have hcard : 2*k+1 ≤ C.card := by
    have hle := Finset.card_union_le A H
    change 2*k+A.card+H.card < m at h
    rw [show C = (A ∪ H)ᶜ from rfl,Finset.card_compl,Fintype.card_fin]
    omega
  have h1 (i) : shortPoint y b A η δ i ∈ Set.Ioo (0:ℝ) 1 :=
    short_nearest hy hb he he' hd hd' rfl
  have h2 (i) (hi : i ∈ C) :
      1/2-2*η ≤ endpointDist (shortPoint y b A η δ i) := by
    have hn := Finset.mem_compl.mp hi
    have ha : i ∉ A := fun h => hn (Finset.mem_union_left _ h)
    have hh : endpointDist (y i) < η := lt_of_not_ge fun hf =>
      hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩))
    have hu := short_move (δ := δ) hy hb (η := η) he he' (v := b) rfl ha
    change 0 < η at he
    linarith
  have h3 : ∑ i ∈ C, endpointDist (shortPoint y b A η δ i) ≤
      ∑ i, endpointDist (shortPoint y b A η δ i) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) fun i _ _ => ?_
    exact le_min (h1 i).1.le (sub_nonneg.mpr (h1 i).2.le)
  have h4 := (Finset.sum_le_sum h2).trans h3
  rw [Finset.sum_const,nsmul_eq_mul] at h4
  have h5 : 2*(k:ℝ)+1 ≤ C.card := by exact_mod_cast hcard
  have h6 : (C.card:ℝ) ≤ m := by exact_mod_cast (by simpa using Finset.card_le_univ C : C.card ≤ m)
  refine ⟨h1,lt_of_lt_of_le ?_ h4⟩
  change (m:ℝ)*η = 1/64 at heq
  nlinarith [mul_le_mul_of_nonneg_right h6 (show 0 ≤ η from he.le)]

end NearCube
