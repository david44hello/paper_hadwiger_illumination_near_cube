-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.CodeData

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m h a q k : ℕ} {S T U C : Finset (Word m)} {F : Set (Euc m)} {c : Bool}

def sphereDensity (b : ℕ → ℕ) (m : ℕ) : ℝ :=
  (m + 1 : ℝ) * b m / (2:ℝ)^m

/-- The two binary density limits of Kabatiansky and Panchenko (1988),
used only for the asymptotic assertions. -/
def kabatianskyPanchenko : Prop :=
  Tendsto (sphereDensity codeSize) atTop (𝓝 1) ∧
    Tendsto (sphereDensity coverSize) atTop (𝓝 1)

theorem density_window (h : kabatianskyPanchenko) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, (1-δ)*(2:ℝ)^(m-1) ≤ (m:ℝ)*codeSize (m-1) ∧
      (m:ℝ)*coverSize (m-1) ≤ (1+δ)*(2:ℝ)^(m-1) := by
  have hl := h.1.eventually (Ioi_mem_nhds (show 1-δ < 1 by linarith))
  have hu := h.2.eventually (Iio_mem_nhds (show 1 < 1+δ by linarith))
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hl.and hu)
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  obtain ⟨h1,h2⟩ := hn (m-1) (by omega)
  change 1-δ < sphereDensity codeSize (m-1) at h1
  change sphereDensity coverSize (m-1) < 1+δ at h2
  have he : ((m-1:ℕ):ℝ) + 1 = m := by exact_mod_cast (show m-1+1=m by omega)
  rw [sphereDensity,he] at h1 h2
  exact ⟨((lt_div_iff₀ (by positivity)).mp h1).le,((div_lt_iff₀ (by positivity)).mp h2).le⟩

end NearCube
