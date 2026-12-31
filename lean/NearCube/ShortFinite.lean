-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.ShortScore
public import NearCube.ShortStep

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {x y z : Euc m} {δ η : ℝ} {u : Fin m → ℝ}

theorem finite_assignment (hk : 1 ≤ k) (hc : shorteningCondition m k s) (hd : separated 5 D) :
    ∃ f : Word m → Finset (Fin m), (∀ v, (f v).card = s) ∧
      ∀ y ∈ unitCube m, (activeCoords y (shortEta m)).card ≤ k →
        m-2*k-s ≤ (activeCoords y (shortEta m)).card →
        ∃ v, v ∉ D ∪ neighborsOf D ∧
          shortPoint y v (f v) (shortEta m) (shortEta m) ∈ kernelRegion m k := by
  have hm : 1 ≤ m := by have := hc.1; omega
  obtain ⟨f,hf,hg⟩ := grid_assignment hk hc hd
  refine ⟨f,hf,?_⟩
  intro y hy h1 h2
  obtain ⟨b,hb⟩ := nearest_exists hy
  obtain ⟨w,hw⟩ := grid_round hm hy
  obtain ⟨v,hv,hv'⟩ := hg b _ h2 h1 w
  obtain ⟨hg',hn⟩ := Finset.mem_sdiff.mp hv'
  exact ⟨v,hn,short_core hm (by have := hc.1; omega : 2*k+s+2 ≤ m)
    (hf v) hy hb rfl hw hg' hv⟩

theorem finite_universal (hk : 1 ≤ k) (hc : shorteningCondition m k s) :
    ∃ V : Finset (Euc m), V.card = 2^m ∧ universal (faceFamily m k) V := by
  have hm : 2*k < m := by have := hc.1; omega
  have hm' : 1 ≤ m := by omega
  obtain ⟨he,he',_⟩ := short_eta hm'
  have he0 : separated 5 (∅ : Finset (Word m)) := fun v hv => (Finset.notMem_empty v hv).elim
  obtain ⟨f,hf,hg⟩ := finite_assignment hk hc he0
  let d := fun v => light v (f v) (shortEta m)
  have hi : Function.Injective d := Function.LeftInverse.injective
    (g := trialWord) (fun v => light_word he v (f v))
  refine ⟨Finset.univ.image d,?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hi]
    simp [Word]
  · intro h
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp h
    exact light_ne hm' he v (f v) hv
  intro F hF z hz
  have hmem := (face_body hk hm hF).frontier_subset hz
  obtain ⟨H,t,x,y,hH,ht,ht',hx,hy,hz',hbin⟩ :=
    face_decomp (k := k) (by omega) hF.2.2.1 (fill_projection hF) hmem
  have hsize := (active_size hbin he).trans_eq hH
  suffices h : ∃ v, shortPoint y v (f v) (shortEta m) (shortEta m) ∈ kernelRegion m k by
    obtain ⟨v,hv⟩ := h
    exact ⟨_,Finset.mem_image_of_mem d (Finset.mem_univ v),
      short_reaches hk hm hF ht ht' hx hz' (sub_pos.mpr he') (light_ne hm' he _ _) hv⟩
  by_cases hhi : m-2*k-s ≤ (activeCoords y (shortEta m)).card
  · obtain ⟨v,_,hv⟩ := hg y hy hsize hhi
    exact ⟨v,hv⟩
  obtain ⟨b,hb⟩ := nearest_exists hy
  exact ⟨b,short_easy hm' hy hb he (by linarith) (by rw [hf]; omega)⟩

/-- Theorem 17.3(a), the finite condition and its product consequence. -/
theorem below_finite (hk : 1 ≤ k) (hc : shorteningCondition m k s) :
    (∃ V : Finset (Euc m), V.card = 2^m ∧ universal (faceFamily m k) V) ∧
    (∀ n, 1 ≤ n → ∀ B : Set (Euc n), ∀ K : Set (Euc n × Euc m), faceHyp k B K →
      illuminationNumber K ≤ 2^m * illuminationNumber B) := by
  obtain ⟨V,hcard,hv⟩ := finite_universal hk hc
  refine ⟨⟨V,hcard,hv⟩,?_⟩
  intro n hn B K h
  rw [← hcard]
  exact lift_faces hn hk (by have := hc.1; omega) h hv

end NearCube
