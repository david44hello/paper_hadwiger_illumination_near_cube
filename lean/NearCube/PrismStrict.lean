-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.PrismCorners
public import NearCube.ClosedPrism
public import NearCube.OppositeMain

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n k : ℕ} {B G : Set (Euc n)} {K : Set (Euc n × Euc m)}
  {p u : Euc n} {z : Euc m} {D : Finset (Word m)} {A : Finset (Word n × Word m)}
  {Z : Set (Euc m)} {d : Word m → Euc m}

theorem rigidity_dimension (hk : 1 ≤ k) (hr : rigidityRange m k) : 2*k < m := by
  rcases hr with h|h|h|⟨s,hs⟩
  · omega
  · omega
  · omega
  have := hs.1
  omega

theorem rigidity_save (hk : 1 ≤ k) (hr : rigidityRange m k) (hn : ¬ (k = 1 ∧ m = 3))
    (hd : separated 5 D) : saves k D := by
  have hu (hm : 3*k < m) := saves_above hk hm (few_of_three hm
    (show separated 3 D from fun v hv w hw h => le_trans (by decide : 3 ≤ 5) (hd v hv w hw h)))
  rcases hr with h|h|h|⟨s,hs⟩
  · exact hu (by omega)
  · exact hu h.2
  · exact saves_reserved hk (by omega) le_rfl hd (reserved_three h.2 h.1 hd)
  exact saves_finite hk hs hd

theorem prism_strict (hn : 1 ≤ n) (hk : 1 ≤ k) (hr : rigidityRange m k)
    (e : Euc n ≃ᵃ[ℝ] Euc n) (h : faceHyp k (e '' unitCube n) K)
    (hne : K ≠ (e '' unitCube n) ×ˢ unitCube m) :
    illuminationNumber K < 2^(n+m) := by
  obtain ⟨b,v,hv⟩ := proper_corner e h hne
  have hm := rigidity_dimension hk hr
  by_cases ht : k = 1 ∧ m = 3
  · obtain ⟨rfl,rfl⟩ := ht
    rw [(straight_properties e h).2.2.2]
    exact closed_prism hn (face_straight e h hk hm) (b := b) (v := v)
      (fun he => hv ((in_straight e).mp he))
  let A : Finset (Word n × Word m) := {(b,v)}
  have hsep (u : Word n) : separated 5 (fiberOmissions A u) := by
    intro x hx y hy hxy
    have h1 : (u,x) = (b,v) := Finset.mem_singleton.mp (Finset.mem_filter.mp hx).2
    have h2 : (u,y) = (b,v) := Finset.mem_singleton.mp (Finset.mem_filter.mp hy).2
    exact (hxy (congrArg Prod.snd (h1.trans h2.symm))).elim
  have hi : productIndependent A := by
    refine ⟨fun u x hx y hy hxy => le_trans (by decide : 2 ≤ 5) (hsep u x hx y hy hxy),?_⟩
    intro w x hx y hy hxy
    have h1 : (x,w) = (b,v) := Finset.mem_singleton.mp (Finset.mem_filter.mp hx).2
    have h2 : (y,w) = (b,v) := Finset.mem_singleton.mp (Finset.mem_filter.mp hy).2
    exact (hxy (congrArg Prod.fst (h1.trans h2.symm))).elim
  have ha (x) (hx : x ∈ A) : (e (cubeCorner x.1),cubeCorner x.2) ∉ K := by
    obtain rfl := Finset.mem_singleton.mp hx
    exact hv
  have hl := saving_global hk hm e h ha hi (fun u => rigidity_save hk hr ht (hsep u))
  rw [fiber_sum,show A.card = 1 from Finset.card_singleton _] at hl
  exact hl

end NearCube
