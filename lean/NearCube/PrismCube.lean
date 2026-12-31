-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NearCube.Defs

@[expose] public section
noncomputable section
open Set Filter HadwigerChromatic
open scoped BigOperators Classical Topology
namespace NearCube

variable {m n k : ℕ} {B G : Set (Euc n)} {K : Set (Euc n × Euc m)}
  {p u : Euc n} {z : Euc m} {D : Finset (Word m)} {A : Finset (Word n × Word m)}
  {Z : Set (Euc m)} {d : Word m → Euc m}

def cubeSplit (n m : ℕ) : Euc (n+m) ≃ₗ[ℝ] Euc n × Euc m :=
  let e : Fin n ⊕ Fin m ≃ Fin (n+m) := finSumFinEquiv
  { toFun := fun x => (WithLp.toLp 2 fun i => x (e (.inl i)),
      WithLp.toLp 2 fun j => x (e (.inr j)))
    invFun := fun p => WithLp.toLp 2 fun i => Sum.elim p.1.ofLp p.2.ofLp (e.symm i)
    left_inv := by
      intro x
      ext i
      obtain ⟨a,rfl⟩ := e.surjective i
      change Sum.elim (fun i => x (e (.inl i))) (fun j => x (e (.inr j))) (e.symm (e a)) = _
      rw [e.symm_apply_apply]
      cases a <;> rfl
    right_inv := by
      rintro ⟨x,y⟩
      apply Prod.ext
      · ext i
        change Sum.elim x.ofLp y.ofLp (e.symm (e (.inl i))) = x i
        rw [e.symm_apply_apply]; rfl
      ext i
      change Sum.elim x.ofLp y.ofLp (e.symm (e (.inr i))) = y i
      rw [e.symm_apply_apply]; rfl
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem cube_split_image (n m : ℕ) :
    (cubeSplit n m).toAffineEquiv '' unitCube (n+m) = unitCube n ×ˢ unitCube m := by
  ext p
  let e : Fin n ⊕ Fin m ≃ Fin (n+m) := finSumFinEquiv
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨fun i => hx (e (.inl i)),fun i => hx (e (.inr i))⟩
  intro hp
  refine ⟨(cubeSplit n m).symm p,?_,(cubeSplit n m).apply_symm_apply p⟩
  intro i
  change Sum.elim p.1.ofLp p.2.ofLp (e.symm i) ∈ Set.Icc (0:ℝ) 1
  cases e.symm i with
  | inl j => exact hp.1 j
  | inr j => exact hp.2 j

theorem prism_cube (e : Euc n ≃ᵃ[ℝ] Euc n) (m : ℕ) :
    ∃ f : Euc (n+m) ≃ᵃ[ℝ] Euc n × Euc m,
      f '' unitCube (n+m) = (e '' unitCube n) ×ˢ unitCube m := by
  let g := e.prodCongr (AffineEquiv.refl ℝ (Euc m))
  refine ⟨(cubeSplit n m).toAffineEquiv.trans g,?_⟩
  change (g ∘ (cubeSplit n m).toAffineEquiv) '' unitCube (n+m) = _
  rw [Set.image_comp,cube_split_image]
  ext p
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,hy⟩
  rintro ⟨⟨x,hx,he⟩,hy⟩
  exact ⟨(x,p.2),⟨hx,hy⟩,Prod.ext he rfl⟩

end NearCube
