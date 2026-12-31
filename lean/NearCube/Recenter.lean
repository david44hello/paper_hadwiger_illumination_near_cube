-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CapClasses

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ} {K : Set (Euc n)} {p r : ℝ}

theorem symmetric_sandwich (hK : IsConvexBody K) (c : Euc n)
    (hc : ∀ x, x ∈ K ↔ (2 : ℝ) • c - x ∈ K)
    (G : Euc n ≃ᵃ[ℝ] Euc n) (z : Euc n)
    (hi : box z r ⊆ G '' K) (ho : G '' K ⊆ Q n) :
    let H := G.trans (AffineEquiv.constVAdd ℝ (Euc n) (-G c))
    box 0 r ⊆ H '' K ∧ H '' K ⊆ Q n ∧ ∀ x, H x = G.linear (x-c) := by
  let H := G.trans (AffineEquiv.constVAdd ℝ (Euc n) (-G c))
  have he (x : Euc n) : H x = G x - G c := by
    change -G c + G x = _
    rw [add_comm,sub_eq_add_neg]
  have hl (x : Euc n) : H x = G.linear (x-c) := by
    rw [he,frame_linear G x,frame_linear G c,map_sub]
    abel
  have hneg (x : Euc n) : G (2 • c - x) = 2 • G c - G x := by
    rw [frame_linear G (2 • c - x),frame_linear G x,frame_linear G c,map_sub,map_nsmul]
    abel
  have hn (x : Euc n) : G ((2:ℝ) • c - x) = (2:ℝ) • G c - G x := by
    simpa only [two_smul] using hneg x
  refine ⟨?_,?_,hl⟩
  · intro x hx
    have h1 : z+x ∈ box z r := by
      intro i
      simpa using hx i
    have h2 : z-x ∈ box z r := by
      intro i
      change |z i - x i - z i| ≤ r
      rw [sub_right_comm,sub_self,zero_sub,abs_neg]
      simpa using hx i
    obtain ⟨a,ha,hea⟩ := hi h1
    obtain ⟨b,hb,heb⟩ := hi h2
    have hA : H a = (z+x)-G c := by rw [he,hea]
    have hB : H ((2:ℝ) • c-b) = (2:ℝ) • G c - (z-x) - G c := by rw [he,hn,heb]
    have ha' := mem_image_of_mem H ha
    have hb' := mem_image_of_mem H ((hc b).mp hb)
    have hv := (hK.affine_image H).convex ha' hb' (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    rw [hA,hB,show (1/2:ℝ) • (z+x-G c) +
      (1/2:ℝ) • ((2:ℝ) • G c - (z-x) - G c) = x by module] at hv
    exact hv
  · rintro _ ⟨x,hx,rfl⟩ i
    have ha := ho (mem_image_of_mem G hx) i
    have hb := ho (mem_image_of_mem G ((hc x).mp hx)) i
    rw [hn] at hb
    change |G x i - 0| ≤ 1 at ha
    change |2 * G c i - G x i - 0| ≤ 1 at hb
    rw [he]
    change |G x i - G c i - 0| ≤ 1
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith

theorem symmetric_level_sub (hp : capRange p) :
    symmetricLevel n p ⊆ distanceLevel n p := by
  rintro K ⟨hb,⟨c,hc⟩,hd⟩
  have ha := distance_attained hb
  rw [hd] at ha
  obtain ⟨_,G,z,hi,ho⟩ := ha
  rw [inv_inv] at hi
  have hs := symmetric_sandwich hb c hc G z hi ho
  exact ⟨hb,⟨_,(box_zero_mono (cap_interval hp).1 _).trans hs.1, hs.2.1⟩,hd.ge⟩

end NearCube
