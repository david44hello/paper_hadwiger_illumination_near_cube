-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.FaceExtension
public import NearCube.FaceCore
public import NearCube.ProfileSpace
public import NearCube.HullSections
public import NearCube.MovingHull
public import NearCube.Tube
public import NearCube.BaseStep
public import NearCube.ProductStep

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m k d : ℕ}

/-- The open region shared by every member of the face family. -/
def kernelRegion (m k : ℕ) : Set (Euc m) :=
  {c | (∀ i, c i ∈ Set.Ioo (0 : ℝ) 1) ∧ (k : ℝ) < ∑ i, endpointDist (c i)}

def mid (m : ℕ) : Euc m := WithLp.toLp 2 (fun _ => 1/2)

theorem region_open (m k : ℕ) : IsOpen (kernelRegion m k) := by
  have co (i : Fin m) : Continuous (fun c : Euc m => c i) := by fun_prop
  have hs : Continuous (fun c : Euc m => ∑ i, endpointDist (c i)) := by
    unfold endpointDist
    fun_prop
  have eq : kernelRegion m k =
      (⋂ i : Fin m, {c : Euc m | c i ∈ Set.Ioo (0 : ℝ) 1}) ∩
        {c : Euc m | (k : ℝ) < ∑ i, endpointDist (c i)} := by
    ext c
    simp [kernelRegion]
  rw [eq]
  exact (isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (co i))).inter
    (isOpen_lt continuous_const hs)

theorem mid_mem (hm : 2*k < m) : mid m ∈ kernelRegion m k := by
  constructor
  · intro i
    change (1/2 : ℝ) ∈ Set.Ioo (0:ℝ) 1
    norm_num
  · have hval : ∀ i : Fin m, endpointDist (mid m i) = 1/2 := by
      intro i
      change min (1/2 : ℝ) (1-1/2) = 1/2
      norm_num
    simp_rw [hval]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (2:ℝ) * k < m := by exact_mod_cast hm
    linarith

theorem core_region {F : Set (Euc m)} (hk : 1 ≤ k) (hm : 2*k < m)
    (hF : F ∈ faceFamily m k) : kernelRegion m k ⊆ F :=
  fun _ hc => interior_subset (core_inside hk hm hF hc.1 hc.2)

theorem face_body {F : Set (Euc m)} (hk : 1 ≤ k) (hm : 2*k < m)
    (hF : F ∈ faceFamily m k) : IsConvexBody F :=
  ⟨hF.2.1, hF.1, mid m, core_inside hk hm hF (mid_mem hm).1 (mid_mem hm).2⟩

/-- A proof of compact lifting using a finite selection of contacts. -/
theorem lift_faces (hd : 1 ≤ d) (hk : 1 ≤ k) (hm : 2*k < m)
    {B : Set (Euc d)} {K : Set (Euc d × Euc m)} (h : faceHyp k B K)
    {V : Finset (Euc m)} (hV : universal (faceFamily m k) V) :
    illuminationNumber K ≤ V.card * illuminationNumber B := by
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  haveI := profile_compact m k
  have hmem : mid m ∈ interior (⋂ p : Profile m k, hull p) := by
    refine mem_interior.mpr ⟨kernelRegion m k, ?_, region_open _ _, mid_mem hm⟩
    exact fun _ hx => mem_iInter.mpr fun p => core_region hk hm (profile_family p).1 hx
  have hopen := moving_hull_interior
    (fun p : Profile m k => (profile_family p).1.2.1) hmem hull_sections
  have hlit (p : Profile m k) : ∃ v ∈ V, Illuminates (hull p) v (start p) := by
    have hf := (profile_family p).1
    have hb := face_body hk hm hf
    exact illuminates_of_illuminates_extremePoints hb
      (U := V) (fun x hx => hV.2 _ hf x (hb.extremePoints_subset_frontier hx))
      _ (profile_family p).2
  have hcont : Continuous (start (m := m) (k := k)) := continuous_subtypeVal.comp
    (continuous_apply none)
  obtain ⟨ε, hε, hs⟩ := uniform_step hull start (mid m) V hcont hopen hlit
  obtain ⟨U, hu, hbase⟩ := base_step hd h.1
  have hprod : B ×ˢ kernelRegion m k ⊆ K :=
    fun p hp => core_region hk hm (all_slices h p.1 hp.1) hp.2
  have hmid (b : Euc d) (hb : b ∈ interior B) : (b, mid m) ∈ interior K := by
    apply interior_mono hprod
    rw [interior_prod_eq, (region_open m k).interior_eq]
    exact ⟨hb, mid_mem hm⟩
  rw [Nat.mul_comm]
  refine le_trans (product_step h.2.1 h.2.2.2.1.subset hmid hbase hV.1 hε ?_)
    (Nat.mul_le_mul_right _ hu)
  intro b z hbz
  have hb : b ∈ B := (h.2.2.1 hbz).1
  obtain ⟨p, hp, hsub⟩ := profile_choice (all_slices h b hb) (x := z) hbz
  obtain ⟨v, hv, t, ht, ht', y, hy, he⟩ := hs p
  exact ⟨v, hv, t, ht, ht', y, hsub hy, by rw [← hp]; exact he⟩

end NearCube
