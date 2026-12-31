-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ShortGrid
public import NearCube.FaceBound

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {x y z : Euc m} {δ η : ℝ} {u : Fin m → ℝ}

def activeCoords (y : Euc m) (η : ℝ) := Finset.univ.filter fun i => η ≤ endpointDist (y i)

def shortPoint (y : Euc m) (v : Word m) (A : Finset (Fin m)) (η δ : ℝ) :=
  y + (1/2-η) • light v A δ

theorem short_eta (hm : 1 ≤ m) : 0 < shortEta m ∧ shortEta m < 1/2 ∧
    (m:ℝ) * shortEta m = 1/64 := by
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold shortEta
  refine ⟨by positivity,?_,?_⟩
  · rw [div_lt_iff₀ (by positivity)]; linarith
  field_simp

theorem active_size (h : ∀ i ∉ H, y i = 0 ∨ y i = 1) (he : 0 < η) :
    (activeCoords y η).card ≤ H.card := by
  apply Finset.card_le_card
  intro i hi
  have hh := (Finset.mem_filter.mp hi).2
  by_contra hn
  rcases h i hn with h|h <;> simp [endpointDist,h,he.not_ge] at hh

theorem grid_round (hm : 1 ≤ m) (hy : y ∈ unitCube m) :
    ∃ w : Fin m → Fin (32*m+1), ∀ i,
      gridWeights w i ≤ 1/2 - endpointDist (y i) ∧
        1/2 - endpointDist (y i) ≤ gridWeights w i + shortEta m := by
  obtain ⟨he,_,heq⟩ := short_eta hm
  let r := fun i => (1/2 - endpointDist (y i))/shortEta m
  have h (i) : 0 ≤ r i ∧ r i ≤ ((32*m:ℕ):ℝ) := by
    obtain ⟨h1,h2⟩ := hy i
    dsimp only [r,endpointDist]
    push_cast
    rw [div_le_iff₀ he]
    refine ⟨div_nonneg ?_ he.le,?_⟩ <;> rcases le_total (y i) (1-y i) with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
    · rw [min_eq_left h]; linarith
    rw [min_eq_right h]; linarith
  let w : Fin m → Fin (32*m+1) := fun i =>
    ⟨⌊r i⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le (h i).2)⟩
  refine ⟨w,fun i => ?_⟩
  have hl := (le_div_iff₀ he).mp (Nat.floor_le (h i).1)
  have hu := (div_lt_iff₀ he).mp (Nat.lt_floor_add_one (r i))
  exact ⟨hl,by simpa [add_mul,gridWeights,w] using hu.le⟩

theorem short_nearest (hy : y ∈ unitCube m) (hb : nearby y b) (he : 0 < η)
    (he' : η < 1/2) (hd : 0 < δ) (hd' : δ ≤ 1) (hi : v i = b i) :
    shortPoint y v A η δ i ∈ Set.Ioo (0:ℝ) 1 := by
  have ht : 0 < 1/2 - η := by linarith
  have hδ : 0 < (1/2-η)*δ := mul_pos ht hd
  have hδ' := mul_le_of_le_one_right ht.le hd'
  obtain ⟨h0,h1⟩ := hy i
  have h := hb i
  change y i + (1/2-η)*((if v i then -1 else 1)*(if i ∈ A then δ else 1)) ∈ _
  rw [hi]
  by_cases ha : i ∈ A <;> cases hv : b i <;>
    simp [ha,cubeCorner,hv,abs_le] at h ⊢ <;> constructor <;> linarith

end NearCube
