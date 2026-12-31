-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.AffineFrame
public import NearCube.BoxOutside
public import NearCube.BoxFree
public import NearCube.BoxNearest
public import NearCube.PatchNear
public import NearCube.FirstLimit
public import NearCube.CoreBoth

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {w v : Word n} {i j : Fin n} {x y p : Euc n}
  {r a A h δ γ η C q β B g : ℝ}

theorem half_in_box (hin : box (0:Euc n) r ⊆ K) (hr : r = 1/Real.sqrt 2) :
    box (0:Euc n) (1/2) ⊆ interior K := by
  have h : 1/2 < r := by rw [hr]; linarith [root_interval.1]
  intro x hx
  exact interior_mono hin (strict_box_mem_interior fun i => (hx i).trans_lt h)

theorem box_nearest (hK : IsConvexBody K) (ho : K ⊆ Q n)
    (hin : box (0:Euc n) r ⊆ K) (hr : r = 1/Real.sqrt 2)
    (hh : boxParams r A h) : nearestOnly K A h A h := by
  intro w i x hx
  rcases patch_near hx (patch_plain hK ho (half_in_box hin hr)) with hn|⟨v,hv,j,hj,hn,hd⟩
  · exact hn
  have ht := hx.2.1 j hj
  exact (box_exclude hK ho (centered_lights hin) hr hh hx.1.1 hj hn
    (hv.elim (fun e => e.symm ▸ ht.1) (fun e => e.symm ▸ ht.2)) hd).elim

private theorem designated_depth (hK : IsConvexBody K) (ho : K ⊆ Q n)
    (hin : box (0:Euc n) r ⊆ K) (hr : r = 1/Real.sqrt 2)
    (hx : x ∈ frontier K) (hn : orthant w x)
    (ht : blocksTest K w x i j 0 h) (hh : 0 < h) (hu : h ≤ 1) :
    depth w x j ≤ 1-r+h*(1-r) := by
  have hb := box_outside hK ho (centered_lights hin) hr hx hn ht hh hu (by norm_num) (by norm_num)
  have hi := (depth_in_cube ho (hK.frontier_subset hx) w i).1
  simpa only [sub_zero,div_one,max_eq_left (sub_le_self _ hi)] using hb

theorem box_fixed (hK : IsConvexBody K) (ho : K ⊆ Q n)
    (hin : box (0:Euc n) r ⊆ K) (hr : r = 1/Real.sqrt 2)
    (hf : failed K w i) :
    ∃ x, fixedLocal K w x r ∧ depth w x i ≤ 0.36 ∧ guardStep K w x i i r 0 0.18 := by
  have h1 : 0.7071 < r := hr ▸ root_interval.1
  have h2 : r < 0.7072 := hr ▸ root_interval.2
  obtain ⟨x,hx,hn,hu,ht⟩ := first_limit (w := w) (i := i) hK hr (by
    intro θ hθ
    obtain ⟨x,hx,hm⟩ := patch_miss hf 0 θ 0 θ (otherEndLight w i 0.228)
    exact ⟨x,hx,box_nearest hK ho hin hr (.inl ⟨rfl,hθ⟩) w i x hx,hm⟩)
  have hout (v) (hv : orthant v x) (j) (hb : blocksTest K v x i j 0 (2*r-1)) :
      depth v x j ≤ 0.415 := by
    have h := designated_depth hK ho hin hr hx hv hb (by linarith) (by linarith)
    have hm := mul_le_mul (show 2*r-1 ≤ 0.4144 by linarith)
      (show 1-r ≤ 0.2929 by linarith) (by linarith) (by norm_num)
    linarith
  have hw : orthant w x := by
    rcases hn with h|h
    · exact h
    exact (hu (box_free hK ho (centered_lights hin) hr hx h
      (fun j hj => hout _ h j (ht j hj).2))).elim
  have hi : blocksTest K w x i i 0 0.228 := hu
  have hd : depth w x i ≤ 0.36 := by
    have h := designated_depth hK ho hin hr hx hw hi (by norm_num) (by norm_num)
    linarith
  have hc := supported_box hin (show 0 ≤ r by linarith)
  refine ⟨x,⟨hK.frontier_subset hx,?_,?_⟩,hd,?_⟩
  · intro j
    by_cases he : j = i
    · subst j; linarith
    linarith [hout _ hw j (ht j he).1]
  · intro j
    by_cases he : j = i
    · subst j
      exact core_guard hK hc (by linarith) (by linarith)
        (by norm_num) (by norm_num) (by norm_num) (by linarith) hx hi
    have htest : blocksTest K w x j j 0 (2*r-1) := by
      have hs : singleTest i j 0 (2*r-1) = singleTest j j 0 (2*r-1) := by
        funext l
        simp [singleTest]
      simpa only [blocksTest, hs] using (ht j he).1
    exact core_guard hK hc (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by linarith) (by linarith) hx htest
  · exact core_guard hK hc (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by linarith) hx hi

theorem box_frame (hn : 2 ≤ n) (hK : IsConvexBody K) (ho : K ⊆ Q n)
    (hin : box (0:Euc n) (1/Real.sqrt 2) ⊆ K)
    (hc : (n-1) * (2 * deficit K * hammingVolume n 5) <
      Nat.choose (n-1) ((15*(n-1)-1)/100)) :
    denseImage K (2 * deficit K * hammingVolume n 6) := by
  have hm : modelParams (1/Real.sqrt 2) 0 0.18 0.34 0.07 0.36 0.393 1.35 0.575 0.70 :=
    Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine affine_frame hn hK ho hm (half_in_box hin rfl) (supported_box hin (by positivity))
    (fun _ => hin) (fun h => (h rfl).elim) (s := (15*(n-1)-1)/100) (by omega) ?_ hc
    (fun _ _ hf => box_fixed hK ho hin rfl hf)
    (box_nearest hK ho hin rfl (.inr ⟨rfl,rfl⟩)) ?_
  · have hh : 100 * ((15*(n-1)-1)/100:ℕ) ≤ 15 * (n-1) := by omega
    have hh' : 100 * (((15*(n-1)-1)/100:ℕ):ℝ) ≤ 15 * ((n-1:ℕ):ℝ) := by exact_mod_cast hh
    linarith
  · intro w i x hx v hv hn' j hj
    have ht := hx.2.1 j hj
    have hb : blocksTest K v x i j 0.18 0.34 :=
      hv.elim (fun e => e.symm ▸ ht.1) (fun e => e.symm ▸ ht.2)
    have hd := box_outside hK ho (centered_lights hin) rfl hx.1.1 hn' hb
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h1 := root_interval.1
    have h0 := (depth_in_cube ho (hK.frontier_subset hx.1.1) v i).1
    constructor
    · have hm' : max (1-1/Real.sqrt 2) ((1-1/Real.sqrt 2-depth v x i)/(1-0.18)) ≤ 0.36 := by
        exact max_le (by linarith) ((div_le_iff₀ (by norm_num)).mpr (by linarith))
      linarith
    by_cases hi : depth v x i < 0.054
    · exact Or.inr ⟨rfl,hi⟩
    have he : (1-1/Real.sqrt 2-depth v x i)/(1-0.18) ≤ 1-1/Real.sqrt 2 :=
      (div_le_iff₀ (by norm_num)).mpr (by linarith)
    rw [max_eq_left he] at hd
    left; linarith

end NearCube
