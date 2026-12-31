-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CommonRow
public import NearCube.PatchAffine
public import NearCube.PatchSelect
public import NearCube.LocalBoth
public import NearCube.CoreGuard
public import NearCube.LocalOrder
public import NearCube.LocalRatio
public import NearCube.LocalMetric
public import NearCube.LocalUnique
public import NearCube.PatchClosed
public import NearCube.PatchMiss
public import NearCube.TrapBalance
public import NearCube.TrapMotion
public import NearCube.NormSigns
public import NearCube.CyclicLayer
public import NearCube.BalanceFactor

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {w v : Word n} {i j : Fin n} {x y p : Euc n}
  {r a A h δ γ η C q β B g : ℝ}

private theorem model_range (hm : modelParams r a A h δ γ η C q β) :
    0 < r ∧ r < 1 ∧ 0 ≤ a ∧ 0 < A ∧ A < r ∧ 0 < δ ∧ 0 < h ∧ δ ≤ 2*r+a-1-h ∧
    0 ≤ γ ∧ γ ≤ 1 ∧ 0 ≤ η ∧ η < 1/2 ∧ 0 ≤ q ∧ q < 1 ∧ 0 ≤ C ∧
    γ ≤ η ∧ q*η ≤ 1-γ ∧ q*C ≤ 1 ∧ η < β*(1-γ/2)-γ/2 := by
  rcases hm with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have := root_interval
    refine ⟨by linarith,by linarith,by norm_num,by norm_num,by linarith,
      by norm_num,by norm_num,by linarith,?_⟩
    norm_num
  · norm_num

theorem strong_of_labels (hn : 1 ≤ n) (ho : K ⊆ Q n)
    (hf : ∀ i, ∃ p, fixedLocal K w p r ∧ depth w p i ≤ γ ∧ guardStep K w p i i r 0 A) :
    ∃ p, strongLocal K w p r A γ := by
  obtain ⟨p,hp,_⟩ := hf ⟨0,hn⟩
  refine ⟨p,hp,?_⟩
  intro i
  obtain ⟨x,hx,hi⟩ := hf i
  rw [local_unique ho hp hx]
  exact hi

/-- Combine the disjoint savings, the pointwise motion estimates and the common row. -/
theorem affine_frame (hn : 2 ≤ n) (hK : IsConvexBody K) (ho : K ⊆ Q n)
    (hm : modelParams r a A h δ γ η C q β)
    (hin : box (0:Euc n) (1/2) ⊆ interior K) (hc : supportedCore K r a)
    (hb : a = 0 → box (0:Euc n) r ⊆ K) (ha : a ≠ 0 → thickHalf n 0.316 ⊆ K)
    {s : ℕ} (hs : s ≤ n-1)
    (hnorm : (β:ℝ) * (n-1:ℕ) ≤ ((n-1:ℕ):ℝ) - 2*s)
    (hcount : (n-1) * (2 * deficit K * hammingVolume n 5) < Nat.choose (n-1) s)
    (hfix : ∀ w : Word n, ∀ i, failed K w i →
      ∃ p, fixedLocal K w p r ∧ depth w p i ≤ γ ∧ guardStep K w p i i r 0 A)
    (hne : nearestOnly K A h A h)
    (hdep : ∀ w : Word n, ∀ i, ∀ x ∈ residualSet K w i A h A h, ∀ v,
      (v = w ∨ v = flipAt w i) → orthant v x →
      ∀ j, j ≠ i → depth v x j < r ∧ (depth v x j ≤ η ∨ (a = 0 ∧ depth v x i < 0.054))) :
    denseImage K (2 * deficit K * hammingVolume n 6) := by
  obtain ⟨hr,hr',ha0,hA,hA',hd,hh,hd',hg,hg',he,he',hq,hq',hC,hge,hqe,hqc,hgap⟩ :=
    model_range hm
  obtain ⟨G,T,hG,hT,hsub,hflip,hfail⟩ := patch_select hK (patch_plain hK ho hin)
  have hn' : 1 ≤ n := by omega
  have hs' (w : Word n) : ∃ p, w ∈ G → strongLocal K w p r A γ := by
    by_cases hw : w ∈ G
    · obtain ⟨p,hp⟩ := strong_of_labels hn' ho (fun i => hfix w i (hfail w hw i))
      exact ⟨p,fun _ => hp⟩
    exact ⟨0,fun h => (hw h).elim⟩
  choose P hP using hs'
  have hp : nearPoints K G P γ :=
    fun w hw => ⟨(hP w hw).1.1,fun j => ((hP w hw).2 j).1⟩
  suffices denseImage K Tᶜ.card by
    obtain ⟨L,hL,hl⟩ := this
    exact ⟨L,hL,hl.trans hT⟩
  apply patch_affine hn' hK hsub hflip hp
  intro i
  have hf := norm_signs hn i hs ((Nat.mul_le_mul_left _ hG).trans_lt hcount) hnorm cyclic_layer
  apply common_row ho hf hp hg hg' he hq' hgap
  intro w hw
  let X := residualSet K w i A h A h
  have hsx : X ⊆ frontier K := fun _ hx => hx.1.1
  have hsx' := hsx.trans hK.frontier_subset
  have ht : trapped X P i w η q := by
    apply trap_motion ho hp hw hsx' hq hC hge hqe hqc
    intro x hx
    obtain ⟨v,hv,hvx⟩ : ∃ v, (v = w ∨ v = flipAt w i) ∧ orthant v x := by
      rcases hne w i x hx with hv | hv
      · exact ⟨w,.inl rfl,hv⟩
      · exact ⟨_,.inr rfl,hv⟩
    have hvG : v ∈ G := hv.elim (fun h => h.symm ▸ (pair_mem hw).1)
      (fun h => h.symm ▸ (pair_mem hw).2.2)
    have hi := hdep w i x hx v hv hvx
    have hgstep : ∀ j, j ≠ i → depth v x j < r ∧ guardStep K v x i j r A δ := by
      intro j hj
      refine ⟨(hi j hj).1,core_guard hK hc hr hr' ha0 (hA'.trans hr') hh hd' (hsx hx) ?_⟩
      rcases hv with rfl|rfl
      · exact (hx.2.1 j hj).1
      · exact (hx.2.1 j hj).2
    have horder := local_order ho (hP v hvG) (hsx' hx) hA.le hA' hd hgstep
    have hratio := local_ratio ho (hP v hvG) (hsx' hx) hA hA' hd hgstep horder
    exact ⟨v,hv,hvx,horder,local_metric ho (hP v hvG) (hsx' hx) hm horder
      (fun j hj => (hi j hj).2) hratio⟩
  obtain ⟨b⟩ := trap_balance hn' hK (hin.trans interior_subset) ho
    (patch_closed hK w i A h A h) hsx (patch_miss (hfail w (pair_mem hw).1 i) A h A h) ht he'
  exact ⟨X,ht,b,balance_factor hm ho hsx' ht hb ha b⟩

end NearCube
