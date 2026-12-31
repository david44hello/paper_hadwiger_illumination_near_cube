-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.SmallBox
public import NearCube.BoxLit
public import NearCube.ShortDegree
public import NearCube.PerfectPaired

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

variable {g : GapData α} {χ : Word n → Bool} {P : Word n → GridCenters m}
  {b : Word n} {U : Set (Euc m)}

theorem GapFamily.small_label (f : GapFamily g K T χ P)
    (ha : alternatingParity χ) (hp : (p,x) ∈ K) :
    ∃ b, trialAgrees b p ∧ (nearestWord x ∈ (P b).centers →
      ∃ i, T ≤ |x i - signedVertex (nearestWord x) i|) := by
  by_cases hb : ∃ b, p = cubeCorner b
  · obtain ⟨b,hb⟩ := hb
    subst p
    refine ⟨b,agrees_corner _,fun h => ?_⟩
    exact (Finset.mem_filter.mp (in_parity.mp ((f.chosen b).1 h)).1).2 x hp
  push Not at hb
  obtain ⟨b,hb,h⟩ := alternating_choice ha hb (nearestWord x)
  refine ⟨b,hb,fun hw => ?_⟩
  have h1 := (in_parity.mp ((f.chosen b).1 hw)).2
  rw [h1] at h
  cases he : χ b <;> simp [he] at h

theorem GapFamily.small (f : GapFamily g K T χ P) (ha : alternatingParity χ)
    (hp : p ∈ unitCube n) (hx : x ∈ Q m) (hk : (p,x) ∈ K) (hs : ¬manyBits g.r x) :
    ∃ d ∈ gapPool g.r T P p, Illuminates (sliceAt K p) (-d) x := by
  have hm := f.dim
  have ht := f.tpos
  have hu := f.tsmall.trans g.max_small.le
  obtain ⟨b,hb,h⟩ := f.small_label ha hk
  have hc := (f.chosen b).2.1
  have ho := (f.chosen b).2.2.1
  let C := (P b).centers
  let w := nearestWord x
  have h1 : ∃ v ∉ C, ∃ i, |x i - (1-g.r)*shortSign C T v i| ≤ 1-T/4 ∧
      ∀ j, j ≠ i → shortSign C T v j = meshSign (w j) := by
    by_cases hw : w ∈ C
    · obtain ⟨i,hi⟩ := h hw
      have hn : flipAt w i ∉ C := by
        intro h'
        have he := (in_parity.mp ((f.chosen b).1 h')).2.trans
          (in_parity.mp ((f.chosen b).1 hw)).2.symm
        rw [odd_flip] at he
        cases hh : oddWord w <;> simp [hh] at he
      refine ⟨flipAt w i,hn,i,small_flip g.pos g.small ht hu hx hw hi,?_⟩
      intro j hj
      have hn' : flipAt (flipAt w i) j ∉ C := fun h' =>
        hj (short_neighbor hc _ j i h' (by rw [flip_twice];exact hw))
      simp only [shortSign,WithLp.ofLp_toLp,ite_eq_right hn',mul_one]
      simp [flipAt,hj]
    obtain ⟨i,hi⟩ : ∃ i, ∀ j, j ≠ i → flipAt w j ∉ C := by
      by_cases hh : ∃ i, flipAt w i ∈ C
      · obtain ⟨i,hi⟩ := hh
        exact ⟨i,fun j hj h' => hj (short_neighbor hc w j i h' hi)⟩
      exact ⟨⟨0,hm⟩,fun j _ h' => hh ⟨j,h'⟩⟩
    exact ⟨w,hw,i,small_same g.pos g.small ht hu hx C i,fun j hj => by simp [shortSign,hi j hj]⟩
  obtain ⟨v,hv,i,hi,hj⟩ := h1
  apply box_lit_illuminates (ρ := T/10) _ (by positivity)
  exact ⟨_,⟨b,hb,gap_short_mem ho hv⟩,short_sign_ne hm ht _ _,1-g.r,
    by linarith [g.small],(f.small_box hx hs hi hj).trans (f.slice hp)⟩

end NearCube
