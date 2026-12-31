-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FairArray
public import NearCube.ShortReserve

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F G : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y : Fin m → Mesh N} {w u : Word m} {S : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {P : Word m → ℝ} {c : Bool} {r t T ε η β : ℝ}

def rotateSmall (x : Euc m) (w : Word m) : Word m :=
  fun i => if |x i| < 1/2 then !w i else w i

theorem rotate_twice (x : Euc m) : Function.Involutive (rotateSmall x) := by
  intro w
  funext i
  by_cases h : |x i| < 1/2 <;> simp only [rotateSmall,h,ite_true,ite_false,not_false_eq_true,Bool.not_not]

theorem rotate_free {x : Euc m} {b : Word m} (hw : w ∈ freeCube (rotateSmall x b) H) :
    rotateSmall x w ∈ freeCube b H := by
  apply in_free_cube.mpr
  intro i hi
  have hh : rotateSmall x w i = rotateSmall x (rotateSmall x b) i := by
    exact congrArg (fun b => if |x i| < 1/2 then !b else b) (in_free_cube.mp hw i hi)
  rw [hh,rotate_twice x b]

theorem side_free_card (hN : 0 < N) (ht : 0 ≤ t)
    (h0 : ∀ i ∈ H, (Y i).2.val = 0) (h1 : ∀ i ∉ H, meshLevel (Y i) = 1)
    (hw : w ∈ freeCube (meshWord Y) H) :
    sideLaw t Y w = (1/2)^H.card := by
  unfold sideLaw arrayMass
  rw [← Finset.prod_subset (Finset.subset_univ H)]
  · have he (i) (hi : i ∈ H) := fair_side_zero hN ht (h0 i hi) (w i)
    rw [Finset.prod_congr rfl he,Finset.prod_const]
  intro i _ hi
  change fairSide t (Y i) (w i) = 1
  rw [fair_fixed hN ht (h1 i hi),ite_eq_left (show (Y i).1 = w i from (in_free_cube.mp hw i hi).symm)]

theorem side_free_half {C : Finset (Word m)} (hN : 0 < N) (ht : 0 ≤ t)
    (h0 : ∀ i ∈ H, (Y i).2.val = 0) (h1 : ∀ i ∉ H, meshLevel (Y i) = 1)
    (hd : separated 5 C) (hh : 4 ≤ H.card) (x : Euc m) :
    ∃ S : Finset (Word m), (1/2:ℝ) ≤ ∑ w ∈ S, sideLaw t Y w ∧
      ∀ w ∈ S, w ∈ freeCube (meshWord Y) H ∧ rotateSmall x w ∉ C ∪ neighborsOf C := by
  let A := freeWords (freeCube (rotateSmall x (meshWord Y)) H) C
  have hw (w) (h : w ∈ A) : rotateSmall x w ∈ freeCube (meshWord Y) H :=
    rotate_free (Finset.mem_sdiff.mp h).1
  refine ⟨A.image (rotateSmall x),?_,?_⟩
  · rw [Finset.sum_image (rotate_twice x).injective.injOn,
      Finset.sum_congr rfl (fun w h => side_free_card hN ht h0 h1 (hw w h)),
      Finset.sum_const,nsmul_eq_mul,one_div,inv_pow,← div_eq_mul_inv,← one_div (2:ℝ),
      div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm]
    exact_mod_cast reserve_half hd (rotateSmall x (meshWord Y)) hh
  intro w h
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
  exact ⟨hw u hu,by rw [rotate_twice x u]; exact (Finset.mem_sdiff.mp hu).2⟩

end NearCube
