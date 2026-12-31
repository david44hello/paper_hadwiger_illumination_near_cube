-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.GapList
public import NearCube.RobustGrid

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

theorem plain_bit (hr : 0 < r) (hu : r ≤ 0.005) (hx : x ∈ Q m) (i : Fin m) :
    let e := |x i - (1-r)*meshSign (nearestWord x i)|
    e ≤ 1-r ∧ e ≤ r + if i ∈ activeBits r x then 1 else 0 := by
  have hi : |x i| ≤ 1 := by simpa using hx i
  dsimp only
  have he : |x i - (1-r)*meshSign (nearestWord x i)| = abs (|x i| - (1-r)) := by
    conv_lhs => rw [nearest_entry x i,mul_comm (1-r),← mul_sub,abs_mul,mesh_sign_abs,one_mul]
  rw [he]
  constructor
  · rw [abs_le]; constructor <;> linarith [abs_nonneg (x i)]
  split
  · rw [abs_le]; constructor <;> linarith [abs_nonneg (x i)]
  rename_i hn
  have hh := lt_of_not_ge (mt in_active.mpr hn)
  rw [abs_le]; constructor <;> linarith

theorem small_same (hr : 0 < r) (hu : r ≤ 0.005) (ht : 0 < T) (ht' : T ≤ r)
    (hx : x ∈ Q m) (C : Finset (Word m)) (i : Fin m) :
    |x i - (1-r)*shortSign C T (nearestWord x) i| ≤ 1-T/4 := by
  by_cases h : flipAt (nearestWord x) i ∈ C
  · have hi : |x i| ≤ 1 := by simpa using hx i
    change |x i - (1-r)*(meshSign (nearestWord x i) * (if flipAt (nearestWord x) i ∈ C then T/3 else 1))| ≤ _
    rw [ite_eq_left h,mul_left_comm]
    conv_lhs => rw [nearest_entry x i,← mul_sub,abs_mul,mesh_sign_abs,one_mul]
    rw [abs_le]
    constructor <;> nlinarith [abs_nonneg (x i)]
  have he : shortSign C T (nearestWord x) i = meshSign (nearestWord x i) := by
    simp [shortSign,h]
  rw [he]
  exact (plain_bit hr hu hx i).1.trans (by linarith)

theorem small_flip (hr : 0 < r) (hu : r ≤ 0.005) (ht : 0 < T) (ht' : T ≤ r)
    (hx : x ∈ Q m) (hc : nearestWord x ∈ C)
    (hi : T ≤ |x i - signedVertex (nearestWord x) i|) :
    |x i - (1-r)*shortSign C T (flipAt (nearestWord x) i) i| ≤ 1-T/4 := by
  have he : shortSign C T (flipAt (nearestWord x) i) i =
      -meshSign (nearestWord x i) * (T/3) := by
    simp only [shortSign,WithLp.ofLp_toLp,flip_twice,hc,ite_true]
    cases h : nearestWord x i <;> simp [flipAt,h,meshSign]
  have hi' : |x i| ≤ 1 := by simpa using hx i
  have hh : T ≤ 1 - |x i| := by
    change T ≤ |x i - meshSign (nearestWord x i)| at hi
    rw [nearest_entry x i,← mul_sub_one,abs_mul,mesh_sign_abs,one_mul,
      abs_of_nonpos (sub_nonpos.mpr hi')] at hi
    linarith
  rw [he,neg_mul,mul_neg,sub_neg_eq_add,mul_left_comm (1-r)]
  conv_lhs => rw [nearest_entry x i,← mul_add,abs_mul,mesh_sign_abs,one_mul]
  rw [abs_le]
  constructor <;> nlinarith [abs_nonneg (x i)]

end NearCube
