-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

/-- One point for the start, and a choice of contact for each k-face. -/
abbrev Label (m k : ℕ) := Option ({H : Finset (Fin m) // H.card = k} × Word m)

def face (m k : ℕ) : Label m k → Set (Euc m)
  | none => unitCube m
  | some (H,w) => {x ∈ unitCube m | ∀ i ∉ H.val, x i = cubeCorner w i}

abbrev Profile (m k : ℕ) := ∀ j : Label m k, ↥(face m k j)

def hull {m k : ℕ} (p : Profile m k) : Set (Euc m) :=
  convexHull ℝ (Set.range fun j => (p j).val)

/-- The first sampled point in a profile. -/
def start {m k : ℕ} (p : Profile m k) : Euc m := (p none).val

theorem profile_example (m k : ℕ) : Nonempty (Profile m k) := by
  refine ⟨fun j => ?_⟩
  cases j with
  | none => exact ⟨cubeCorner (fun _ => false), cubeCorner_mem_unitCube _⟩
  | some pair =>
    rcases pair with ⟨H,w⟩
    exact ⟨cubeCorner w, cubeCorner_mem_unitCube _, fun _ _ => rfl⟩

end NearCube
