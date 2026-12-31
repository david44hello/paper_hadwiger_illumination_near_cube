-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {n : ℕ}

abbrev Sample (n : ℕ) := Finset (Fin n)
abbrev Exchange (n : ℕ) := Σ _ : Sample n, Fin n × Fin n

def exchanges (O : Sample n) (s : ℕ) : Finset (Exchange n) :=
  (O.powersetCard s).sigma (fun A => A ×ˢ (O \ A))

def reverseSwap (q : Exchange n) : Exchange n :=
  ⟨insert q.2.2 (q.1.erase q.2.1),q.2.2,q.2.1⟩

def sampleSum (w : Fin n → ℝ) (A : Sample n) : ℝ := ∑ i ∈ A, w i

def jump (w : Fin n → ℝ) (q : Exchange n) : ℝ := w q.2.1 - w q.2.2

def squareSum (w : Fin n → ℝ) (A : Sample n) : ℝ := ∑ i ∈ A, (w i)^2

def jumpVariance (O : Sample n) (w : Fin n → ℝ) (A : Sample n) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ O \ A, (w i - w j)^2

theorem exchange_info {O : Sample n} {s : ℕ} {q : Exchange n}
    (h : q ∈ exchanges O s) :
    q.1 ∈ O.powersetCard s ∧ q.2.1 ∈ q.1 ∧ q.2.2 ∈ O ∧ q.2.2 ∉ q.1 := by
  simpa only [exchanges,Finset.mem_sigma,Finset.mem_product,Finset.mem_sdiff] using h

theorem reverse_info {O : Sample n} {s : ℕ} {q : Exchange n} (h : q ∈ exchanges O s) :
    reverseSwap q ∈ exchanges O s ∧ reverseSwap (reverseSwap q) = q := by
  rcases q with ⟨A,i,j⟩
  obtain ⟨ha,hi,hj,hn⟩ := exchange_info h
  change A ∈ O.powersetCard s at ha
  change i ∈ A at hi
  change j ∈ O at hj
  change j ∉ A at hn
  have hji : j ≠ i := by rintro rfl; contradiction
  have he : j ∉ A.erase i := fun h => hn (Finset.mem_of_mem_erase h)
  obtain ⟨hu,hc⟩ := Finset.mem_powersetCard.mp ha
  constructor
  · simp only [exchanges,reverseSwap,Finset.mem_sigma,Finset.mem_product,
      Finset.mem_sdiff,Finset.mem_powersetCard]
    refine ⟨⟨Finset.insert_subset hj ((Finset.erase_subset i A).trans hu),?_⟩,
      Finset.mem_insert_self _ _,hu hi,?_⟩
    · rw [Finset.card_insert_of_notMem he,Finset.card_erase_of_mem hi,
        Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i,hi⟩),hc]
    · simp [Ne.symm hji]
  · simp only [reverseSwap, Finset.erase_insert he,Finset.insert_erase hi]

theorem exchange_sum (O : Sample n) (s : ℕ) (F : Exchange n → ℝ) :
    (∑ q ∈ exchanges O s, F (reverseSwap q)) = ∑ q ∈ exchanges O s, F q := by
  refine Finset.sum_bij' (fun q _ => reverseSwap q) (fun q _ => reverseSwap q)
    (fun q h => (reverse_info h).1) (fun q h => (reverse_info h).1)
    (fun q h => (reverse_info h).2) (fun q h => (reverse_info h).2) (fun q _ => rfl)

theorem exchange_sub {O : Sample n} {s : ℕ} {q : Exchange n} (w : Fin n → ℝ)
    (h : q ∈ exchanges O s) :
    sampleSum w (reverseSwap q).1 = sampleSum w q.1 - jump w q := by
  obtain ⟨_,hi,_,hj⟩ := exchange_info h
  have he : q.2.2 ∉ q.1.erase q.2.1 := fun h => hj (Finset.mem_of_mem_erase h)
  simp only [sampleSum,reverseSwap,jump,Finset.sum_insert he]
  linarith [Finset.add_sum_erase q.1 w hi]

end NearCube
