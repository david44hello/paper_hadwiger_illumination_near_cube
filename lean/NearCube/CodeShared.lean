-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeRound

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {α β : Type} [DecidableEq α] [DecidableEq β] {N : α → Finset β} {H : Finset α}

theorem image_gain {M : Finset α} (f : α → β) (hs : M ⊆ H)
    (h : ∀ v ∈ M, ∃ u ∈ H, u ≠ v ∧ f u = f v) :
    2 * (H.image f).card + M.card ≤ 2 * H.card := by
  have h1 := Finset.card_eq_sum_card_fiberwise (s := H) (t := H.image f) (f := f)
    (fun _ => Finset.mem_image_of_mem _)
  have h2 := Finset.card_eq_sum_card_fiberwise (s := M) (t := H.image f) (f := f)
    (fun _ hv => Finset.mem_image_of_mem _ (hs hv))
  rw [h1,h2,Finset.mul_sum,show 2 * (H.image f).card = ∑ _u ∈ H.image f, 2 by simp [mul_comm],
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y hy => ?_
  obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hy
  have hpos : 0 < (H.filter fun v => f v = y).card :=
    Finset.card_pos.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,he⟩⟩
  have hle := Finset.card_le_card (Finset.filter_subset_filter (fun v => f v = y) hs)
  by_cases hne : (M.filter fun v => f v = y).Nonempty
  · obtain ⟨v,hv⟩ := hne
    obtain ⟨hv,he'⟩ := Finset.mem_filter.mp hv
    obtain ⟨w,hw,hw',he''⟩ := h v hv
    have hh : 1 < (H.filter fun v => f v = y).card :=
      Finset.one_lt_card.mpr ⟨w,Finset.mem_filter.mpr ⟨hw,he''.trans he'⟩,
      v,Finset.mem_filter.mpr ⟨hs hv,he'⟩,hw'⟩
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty]
  omega

variable {k : ℕ} [NeZero k] {label : α → Fin k}

theorem shared_choices [Nonempty β] (hinj : Set.InjOn label (H : Set α))
    (hn : ∀ v ∈ H, (N v).Nonempty) (c : Fin k) :
    ∃ f : α → β, (∀ v ∈ H, f v ∈ N v) ∧
      2 * (H.image f).card + (roundClients N H label c).card ≤ 2 * H.card := by
  let M := roundClients N H label c
  let pool := fun v => (N v).filter fun b =>
    ∀ u ∈ conflicts N H v, label v + label u = c → b ∈ N u
  have hun (v u w) (hu : u ∈ conflicts N H v) (hw : w ∈ conflicts N H v)
      (he : label v + label u = c) (he' : label v + label w = c) : u = w :=
    hinj (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hw).1
      (add_left_cancel (he.trans he'.symm))
  have hne (v) (hv : v ∈ H) : (pool v).Nonempty := by
    by_cases h : v ∈ M
    · obtain ⟨_,u,hu,he⟩ := round_mem.mp h
      obtain ⟨b,hb⟩ := (Finset.mem_filter.mp hu).2.2
      refine ⟨b,Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hb).2,?_⟩⟩
      intro w hw he'
      rw [hun v w u hw hu he' he]
      exact (Finset.mem_inter.mp hb).1
    obtain ⟨b,hb⟩ := hn v hv
    exact ⟨b,Finset.mem_filter.mpr ⟨hb,fun u hu he => (h (round_mem.mpr ⟨hv,u,hu,he⟩)).elim⟩⟩
  have hp (X : Finset β) (hx : X.Nonempty) : ∃ b, b ∈ X := hx
  choose! pick hpick using hp
  let f := fun v => pick (pool v)
  refine ⟨f,fun v hv => (Finset.mem_filter.mp (hpick _ (hne v hv))).1,?_⟩
  apply image_gain f (fun v hv => (round_mem.mp hv).1)
  intro v hv
  obtain ⟨hv,u,hu,he⟩ := round_mem.mp hv
  obtain ⟨hu',hne',hh⟩ := Finset.mem_filter.mp hu
  have hvu : v ∈ conflicts N H u :=
    Finset.mem_filter.mpr ⟨hv,hne'.symm,by rw [Finset.inter_comm]; exact hh⟩
  have hrev : label u + label v = c := by rw [add_comm,he]
  refine ⟨u,hu',hne',congrArg pick ?_⟩
  ext b
  constructor
  · intro hb
    obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr ⟨hb' v hvu hrev,fun w hw he' => ?_⟩
    rw [hun v w u hw hu he' he]; exact hb
  intro hb
  obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp hb
  refine Finset.mem_filter.mpr ⟨hb' u hu he,fun w hw he' => ?_⟩
  rw [hun u w v hw hvu he' hrev]; exact hb

end NearCube
