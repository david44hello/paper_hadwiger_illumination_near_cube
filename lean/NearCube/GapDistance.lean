-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FairFlip

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n N : ℕ} {F : Set (Euc m)} {K : Set (Euc n × Euc m)} {p : Euc n}
  {Y V : Fin m → Mesh N} {w u : Word m} {S C : Finset (Word m)} {H : Finset (Fin m)}
  {i j : Fin m} {x z q d : Euc m} {α a r h t L T ε β δ ρ : ℝ}

theorem far_distance (ht : 0 < T) (hf : F.Nonempty) :
    w ∈ farWords F T ↔ T ≤ cornerDistance F w := by
  simp only [farWords,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [cornerDistance,
    Metric.le_infDist (hf.image _)]
  have he (x : Euc m) : T ≤ dist (signedVertex w).ofLp x.ofLp ↔
      ∃ i, T ≤ |x i - signedVertex w i| := by
    rw [dist_comm,dist_eq_norm,← not_lt,pi_norm_lt_iff ht]
    simp only [Pi.sub_apply,Real.norm_eq_abs,not_forall,not_lt]
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    exact (he x).mpr (h x hx)
  intro h x hx
  exact (he x).mp (h (mem_image_of_mem _ hx))

theorem corner_distance_pos (hc : IsCompact F) (hf : F.Nonempty)
    (hw : signedVertex w ∉ F) : 0 < cornerDistance F w := by
  have ht : Continuous (fun x : Euc m => x.ofLp) := by fun_prop
  apply (Metric.infDist_pos_iff_notMem_closure (hf.image _)).mp
  rw [(hc.image ht).isClosed.closure_eq]
  rintro ⟨x,hx,he⟩
  have hh : x = signedVertex w := by ext i;exact congrFun he i
  exact hw (hh ▸ hx)

end NearCube
