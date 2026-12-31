-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.OppositeCount
public import NearCube.OppositeScale

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k s a q : ℕ} {C D U V : Finset (Word m)} {v w b : Word m}
  {A H L : Finset (Fin m)} {i j : Fin m}

variable {f g : Word m → Fin m}

def pairChoices (b : Word m) (H : Finset (Fin m)) (D : Finset (Word m))
    (i : Fin m) (w : ↥(lowWords i)) : Finset (Fin m × Fin m) :=
  if w.val ∈ pairSet b H D then H ×ˢ H else ∅

theorem pair_mass (hk : 31 ≤ k) (hm : m = 3*k) (hh : H.card = pairBits k)
    (hi : i ∈ H) (hd : separated 5 D) (b : Word m) :
    ((m:ℝ)*(6/5)) * (Finset.univ : Finset (Fin m × Fin m)).card ≤
      ∑ w : ↥(lowWords i), ((pairChoices b H D i w).card:ℝ) := by
  have hc := half_count (C := pairSet b H D) hi (by
    intro v hv
    have hf := mem_pair_set.mp hv
    exact mem_pair_set.mpr ⟨hf.2,by simpa using hf.1⟩)
  have ha := pair_set_bound hd b (show 14 ≤ H.card by unfold pairBits at hh; omega)
  have hl := pair_budget hk hm hh
    (show 7 * 2^H.card ≤ 20 * (lowWords i ∩ pairSet b H D).card by omega)
  let F := fun v => if v ∈ pairSet b H D then (H.card:ℝ) * H.card else 0
  have he : ∑ w : ↥(lowWords i), ((pairChoices b H D i w).card:ℝ) =
      ∑ w ∈ lowWords i, F w := by
    rw [← Finset.sum_attach (lowWords i) F]
    change ∑ w ∈ (lowWords i).attach, _ = _
    apply Finset.sum_congr rfl
    intro w _
    by_cases hv : w.val ∈ pairSet b H D <;> simp [pairChoices,hv,F]
  rw [he]
  unfold F
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  exact hl

end NearCube
