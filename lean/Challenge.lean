-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators Classical Topology

namespace HadwigerChromatic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

def IsConvexBody (K : Set E) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

def Illuminates (K : Set E) (u x : E) : Prop :=
  u ≠ 0 ∧ ∃ s : ℝ, 0 < s ∧ x + s • u ∈ interior K

def IlluminatesSet (K : Set E) (U : Finset E) (X : Set E) : Prop :=
  ∀ x ∈ X, ∃ u ∈ U, Illuminates K u x

noncomputable def minLights (K : Set E) (X : Set E) : ℕ :=
  sInf {m : ℕ | ∃ U : Finset E, U.card ≤ m ∧ IlluminatesSet K U X}

noncomputable def illuminationNumber (K : Set E) : ℕ :=
  minLights K (frontier K)

def IsPolytope (K : Set E) : Prop :=
  ∃ S : Finset E, K = convexHull ℝ (S : Set E)

def vertSet (B : Set E) : Set E :=
  B.extremePoints ℝ

def polytopeGraph (B : Set E) : SimpleGraph (vertSet B) where
  Adj p q := p.1 ≠ q.1 ∧ ∃ f : E →ₗ[ℝ] ℝ, {x ∈ B | ∀ y ∈ B, f y ≤ f x} = segment ℝ p.1 q.1
  symm := ⟨fun p q h => ⟨h.1.symm, let ⟨f, hf⟩ := h.2; ⟨f, hf.trans (segment_symm ℝ p.1 q.1)⟩⟩⟩
  loopless := ⟨fun _p h => h.1 rfl⟩

def IsCentrallySymmetric (K : Set E) : Prop :=
  ∃ c : E, ∀ x, x ∈ K ↔ (2 : ℝ) • c - x ∈ K

def unitCube (d : ℕ) : Set (Euc d) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

def IsParallelotope {d : ℕ} (K : Set (Euc d)) : Prop :=
  ∃ e : Euc d ≃ᵃ[ℝ] Euc d, e '' unitCube d = K

noncomputable def indepNumberOn {V : Type*} (G : SimpleGraph V) (S : Set V) : ℕ :=
  sSup {k : ℕ | ∃ I : Finset V, (I : Set V) ⊆ S ∧
    (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧ I.card = k}

def cubeCorner {d : ℕ} (b : Fin d → Bool) : Euc d :=
  WithLp.toLp 2 (fun i => if b i then (1 : ℝ) else 0)

end HadwigerChromatic

open HadwigerChromatic
namespace NearCube
section
variable {n d m : ℕ}

def box (z : Euc n) (r : ℝ) : Set (Euc n) :=
  {x | ∀ i, |x i - z i| ≤ r}

def Q (n : ℕ) : Set (Euc n) := box 0 1

def thickHalf (n : ℕ) (a : ℝ) : Set (Euc n) :=
  {x | ∃ y ∈ box (0 : Euc n) (1/2), ∑ i, |x i - y i| ≤ a}

def distanceFactors (K : Set (Euc n)) : Set ℝ :=
  {t | 1 ≤ t ∧ ∃ (G : Euc n ≃ᵃ[ℝ] Euc n) (z : Euc n),
    box z t⁻¹ ⊆ G '' K ∧ G '' K ⊆ Q n}

def cubeDistance (K : Set (Euc n)) : ℝ := sInf (distanceFactors K)

def hadwiger (K : Set (Euc n)) : Prop :=
  illuminationNumber K ≤ 2^n ∧ (illuminationNumber K = 2^n ↔ IsParallelotope K)

abbrev Word (n : ℕ) := Fin n → Bool

def signedVertex (w : Word n) : Euc n :=
  WithLp.toLp 2 (fun i => if w i then 1 else -1)

def truncated (m : ℕ) (α : ℝ) : Set (Euc m) :=
  {x ∈ Q m | ∑ i, |x i| ≤ α * m}

def sliceAt (K : Set (Euc d × Euc m)) (b : Euc d) : Set (Euc m) :=
  {x | (b,x) ∈ K}

def meetsFaces (k : ℕ) (F : Set (Euc m)) : Prop :=
  ∀ H : Finset (Fin m), H.card = k → ∀ w : Word m, ∃ x ∈ F,
    ∀ i ∉ H, x i = cubeCorner w i

def faceFamily (m k : ℕ) : Set (Set (Euc m)) :=
  {F | IsCompact F ∧ Convex ℝ F ∧ F ⊆ unitCube m ∧ meetsFaces k F}

def faceHyp (k : ℕ) (B : Set (Euc d)) (K : Set (Euc d × Euc m)) : Prop :=
  IsConvexBody B ∧ IsConvexBody K ∧ K ⊆ B ×ˢ unitCube m ∧ Prod.fst '' K = B ∧
    ∀ b ∈ B.extremePoints ℝ, sliceAt K b ∈ faceFamily m k

def universal (family : Set (Set (Euc m))) (V : Finset (Euc m)) : Prop :=
  (0 : Euc m) ∉ V ∧ ∀ F ∈ family, IlluminatesSet F V (frontier F)

def diagonal (w : Word m) : Euc m := -signedVertex w

def diagonals (m : ℕ) : Finset (Euc m) :=
  Finset.univ.image (@diagonal m)

def meetsOpenEdges (F : Set (Euc m)) : Prop :=
  ∀ (w : Word m) (i : Fin m), ∃ x ∈ F, x i ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ j, j ≠ i → x j = cubeCorner w j

def absent (F : Set (Euc m)) : Finset (Word m) :=
  Finset.univ.filter (fun w => cubeCorner w ∉ F)

def separated (k : ℕ) (A : Finset (Word m)) : Prop :=
  ∀ v ∈ A, ∀ w ∈ A, v ≠ w → k ≤ hammingDist v w

def maxSeparated (k : ℕ) (S : Finset (Word m)) : ℕ :=
  (S.powerset.filter (separated k)).sup Finset.card

def hammingVolume (m r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (r+1), Nat.choose m j

def capCount (n : ℕ) (p : ℝ) : ℕ :=
  sInf {a : ℕ | ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    (Finset.univ.filter fun A : Finset (Fin n) => ∑ i ∈ A, w i < p).card = a}

def tiltZ (t : ℝ) : ℝ := (2 - Real.exp (-t)) / (2 * (1+t))

def rate (α : ℝ) : ℝ := ⨆ t : Set.Ici (0 : ℝ), Real.exp (-t.val * α) / tiltZ t

def alphaStar : ℝ :=
  ⨆ t : Set.Ioi (0 : ℝ), Real.log ((1+t.val)/(2 - Real.exp (-t.val))) / t.val

def universalCount (m : ℕ) (α : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ V : Finset (Euc m), V.card = k ∧
    universal {F | IsConvexBody F ∧ truncated m α ⊆ F ∧ F ⊆ Q m} V}

end
section
variable {m n : ℕ}

abbrev Coords (n : ℕ) := Fin n → ℝ

def flipAt (w : Word n) (i : Fin n) : Word n := Function.update w i (! w i)

def flipsInto (w : Word n) (A : Finset (Word n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => flipAt w i ∈ A)

def paritySign (v : Word m) : ℝ := ∏ j, diagonal v j

def bias (p : Fin m) (ε : ℝ) (v : Word m) : Euc m :=
  WithLp.toLp 2 fun i => (1 + if i = p then ε * paritySign v else 0) * diagonal v i

def trialSign (v : Word m) (i : Fin m) : ℝ := if v i then -1 else 1

def edgeGap (v : Word m) (z : Euc m) (i : Fin m) : ℝ :=
  |z i - cubeCorner v i|

def inwardAt (v : Word m) (w : Coords m) : Euc m :=
  WithLp.toLp 2 (fun i => trialSign v i * w i)

def pointsIn (v : Word m) (d : Euc m) : Prop :=
  ∃ w : Coords m, (∀ i, 0 < w i) ∧ d = inwardAt v w

def hasNeighbor (A : Finset (Word m)) (v : Word m) : Prop :=
  ∃ i, flipAt v i ∉ A

def oddWord (v : Word m) : Bool := decide (paritySign v = -1)

def colorClass (m : ℕ) (c : Bool) : Finset (Word m) :=
  Finset.univ.filter (fun v => oddWord v = c)

def byParity (T : Finset (Word m)) (c : Bool) : Finset (Word m) :=
  T ∩ colorClass m c

def codeSize (m : ℕ) : ℕ := maxSeparated 3 (Finset.univ : Finset (Word m))

def coversWords (S : Finset (Word m)) : Prop :=
  ∀ v : Word m, ∃ w ∈ S, hammingDist v w ≤ 1

def coverSize (m : ℕ) : ℕ :=
  sInf {k | ∃ S : Finset (Word m), S.card = k ∧ coversWords S}

def cutRadii (S : Finset (Word m)) (r : Word m → Coords m) : Prop :=
  (∀ v ∈ S, ∀ i, 0 < r v i ∧ r v i ≤ 1) ∧
    ∀ v ∈ S, ∀ i, flipAt v i ∈ S → r v i + r (flipAt v i) i ≤ 1

def cutValue (r : Word m → Coords m) (v : Word m) (x : Euc m) : ℝ :=
  ∑ i, edgeGap v x i / r v i

def cutBody (S : Finset (Word m)) (r : Word m → Coords m) : Set (Euc m) :=
  {x ∈ unitCube m | ∀ v ∈ S, 1 ≤ cutValue r v x}

def cutPoint (v : Word m) (i : Fin m) (t : ℝ) : Euc m :=
  WithLp.toLp 2 fun k => if k = i then (if v k then 1-t else t) else cubeCorner v k

def cutRow (r : Word m → Coords m) (v : Word m) (a : Coords m) (i : Fin m) : Prop :=
  a i / r (flipAt v i) i < ∑ j ∈ Finset.univ.erase i, a j / r (flipAt v i) j

def cutBad (S : Finset (Word m)) (r : Word m → Coords m) : Finset (Word m) :=
  Finset.univ.filter fun v => (∀ i, flipAt v i ∈ S) ∧
    ¬ ∃ a, (∀ j, 0 < a j) ∧ ∀ i, cutRow r v a i

def cutFree (r : Word m → Coords m) (A : Finset (Word m)) (v : Word m) : Finset (Fin m) :=
  Finset.univ.filter fun i => flipAt v i ∉ A ∧ r (flipAt v i) i < 1

def cutTouch (S : Finset (Word m)) (r : Word m → Coords m) (v : Word m) (i : Fin m) : Prop :=
  v ∈ S ∧ flipAt v i ∈ S ∧ r v i + r (flipAt v i) i = 1

def cutForced (S : Finset (Word m)) (r : Word m → Coords m) (A : Finset (Word m)) :
    Finset (Word m) :=
  (cutBad S r \ A).filter fun v => cutFree r A v = ∅

def cutPairs (S : Finset (Word m)) (r : Word m → Coords m) (A : Finset (Word m)) :
    Finset (Finset (Word m)) :=
  (cutBad S r \ A).biUnion fun v =>
    (Finset.univ.filter fun i => cutTouch S r v i ∧ flipAt v i ∈ cutBad S r \ A ∧
      cutFree r A v = {i} ∧ cutFree r A (flipAt v i) = {i}).image fun i => {v,flipAt v i}

def cutPenalty (S : Finset (Word m)) (r : Word m → Coords m) (A : Finset (Word m)) : ℕ :=
  (cutForced S r A).card + (cutPairs S r A).card

def cutSave (S : Finset (Word m)) (r : Word m → Coords m) : ℕ :=
  (S.powerset.filter (separated 2)).sup fun A => A.card - cutPenalty S r A

def parityMin (T : Finset (Word m)) : ℕ :=
  min (byParity T false).card (byParity T true).card

def openBody (F : Set (Euc m)) : Prop :=
  IsConvexBody F ∧ F ⊆ unitCube m ∧ meetsOpenEdges F

def middleContacts (F : Set (Euc m)) : Prop :=
  ∀ v i, ∀ t ∈ Set.Icc (1/4:ℝ) (3/4), cutPoint v i t ∈ F

def flatExample (F : Set (Euc m)) : Prop :=
  openBody F ∧ middleContacts F ∧ IsPolytope F ∧
    ∃ r, cutRadii (absent F) r ∧ F = cutBody (absent F) r

def positiveList (F : Set (Euc m)) (A : Finset (Word m)) (D : Word m → Euc m) : Prop :=
  (∀ v, pointsIn v (D v)) ∧ ∀ z ∈ F, ∃ v ∉ A, Illuminates F (D v) z

def perfectLimit (m : ℕ) (improved : Bool) : ℕ :=
  2^(m-1) + 2^(m-1)/(m+1) + (if improved then 2^(m-1) else 2^m) / (m+1)^2

def fiberOmissions (A : Finset (Word n × Word m)) (b : Word n) : Finset (Word m) :=
  Finset.univ.filter fun v => (b,v) ∈ A

def productIndependent (A : Finset (Word n × Word m)) : Prop :=
  (∀ b, separated 2 (fiberOmissions A b)) ∧
    ∀ v, separated 2 (Finset.univ.filter fun b => (b,v) ∈ A)

def alternatingParity (χ : Word n → Bool) : Prop := ∀ b i, χ (flipAt b i) = !χ b

def alternatingFibers (K : Set (Euc n × Euc m)) (e : Euc n ≃ᵃ[ℝ] Euc n)
    (improved : Bool) : Prop :=
  IsConvexBody K ∧ K ⊆ (e '' unitCube n) ×ˢ unitCube m ∧
    ∃ χ : Word n → Bool, alternatingParity χ ∧
      ∀ b : Word n, let F := sliceAt K (e (cubeCorner b));
        meetsOpenEdges F ∧ colorClass m (χ b) ⊆ absent F ∧
          (improved = true → absent F ⊆ colorClass m (χ b))

def edgeLimit (m : ℕ) (improved : Bool) (l : ℕ) : Prop :=
  (∀ F : Set (Euc m), ∀ c, openBody F → colorClass m c ⊆ absent F →
    (improved = true → absent F ⊆ colorClass m c) → illuminationNumber F ≤ l) ∧
  (∀ n, 1 ≤ n → ∀ e : Euc n ≃ᵃ[ℝ] Euc n, ∀ K : Set (Euc n × Euc m),
    alternatingFibers K e improved → illuminationNumber K ≤ 2^n * l)

def sharpEdges (m l : ℕ) : Prop :=
  (∀ c, ∃ F : Set (Euc m), flatExample F ∧ absent F = colorClass m c ∧
    illuminationNumber F = l) ∧
  (∃ F : Set (Euc m), flatExample F ∧ absent F = Finset.univ ∧
    illuminationNumber F = l ∧
    ∀ n, 1 ≤ n → alternatingFibers (unitCube n ×ˢ F) (AffineEquiv.refl ℝ (Euc n)) false ∧
      illuminationNumber (unitCube n ×ˢ F) = 2^n * l)

def edgeValues (G : Finset (Word m) → Prop) : Set ℕ :=
  {n | ∃ F : Set (Euc m), openBody F ∧ G (absent F) ∧ illuminationNumber F = n}

def edgeMaximum (G : Finset (Word m) → Prop) : ℕ := sSup (edgeValues G)

def codePair (m h a : ℕ) (S : Finset (Word m)) : Prop :=
  S.card = h ∧ maxSeparated 2 S = a

def codeAlpha (m a : ℕ) (S : Finset (Word m)) : Prop := maxSeparated 2 S = a

def codeCount (m h : ℕ) (S : Finset (Word m)) : Prop := S.card = h

def codeParity (m : ℕ) (c : Bool) (S : Finset (Word m)) : Prop := S = colorClass m c

def edgeCorrection (G : Finset (Word m) → Prop) (a : ℕ) : ℝ :=
  edgeMaximum G + (a : ℝ) - (2:ℝ)^m

def allMissing (m : ℕ) (S : Finset (Word m)) : Prop := S = Finset.univ

def oneMissing (m : ℕ) (S : Finset (Word m)) : Prop := ∃ c, S = colorClass m c

def finiteCoding (G : Finset (Word m) → Prop) (a : ℕ) : Prop :=
  IsGreatest (edgeValues G) (edgeMaximum G) ∧
  (∃ F : Set (Euc m), flatExample F ∧ G (absent F) ∧
    illuminationNumber F + a = 2^m + min (a/m) (codeSize (m-1))) ∧
  2^m + min (a/m) (codeSize (m-1)) ≤ edgeMaximum G + a ∧
  edgeMaximum G + a ≤ 2^m + a * coverSize (m-1) / 2^(m-1) ∧
  ((∃ k : ℕ, m = 2^k) ∨ a < (m+1)^2/4 → edgeMaximum G + a = 2^m + a/m) ∧
  (a < m → edgeMaximum G + a = 2^m)

def relativeCorrection (G : Finset (Word m) → Prop) (a : ℕ) (ε : ℝ) : Prop :=
  |edgeCorrection G a - ((a/m:ℕ):ℝ)| ≤ ε * ((a/m:ℕ):ℝ)

def shorteningWeight (m s h : ℕ) : ℝ :=
  let a := h/2
  if a ≤ s then ((2:ℝ)^a * h.choose a * (m-h).choose (s-a)) / (m.choose s : ℝ) else 0

def shorteningCondition (m k s : ℕ) : Prop :=
  2 ≤ m-2*k-s ∧ ∀ h : ℕ, m-2*k-s ≤ h → h ≤ k →
    8 * (m:ℝ) * Real.log (128*m) ≤ shorteningWeight m s h

def fewNeighbors (k : ℕ) (D : Finset (Word m)) : Prop :=
  separated 2 D ∧ ∀ w ∉ D, (flipsInto w D).card ≤ m-3*k

def localSaving (K : Set (Euc n × Euc m)) (G : Set (Euc n)) (D : Finset (Word m)) : Prop :=
  ∃ W : Finset (Euc n × Euc m), W.card + D.card ≤ 2^m ∧
    IlluminatesSet K W {p ∈ frontier K | p.1 ∈ G}

def jointEntropy (u v : ℝ) := (u+v)*Real.log (u+v) - u*Real.log u - v*Real.log v

def shortThreshold (r : ℝ) := 3/2*Real.log 2 + jointEntropy (r-5/2) (3/2) - jointEntropy (r-2) 2

def binaryH (p : ℝ) : ℝ := -p*Real.log p - (1-p)*Real.log (1-p)

def belowConclusion (m k : ℕ) : Prop :=
  (∃ V : Finset (Euc m), V.card = 2^m ∧ universal (faceFamily m k) V) ∧
    (∀ n, 1 ≤ n → ∀ B : Set (Euc n), ∀ K : Set (Euc n × Euc m), faceHyp k B K →
      illuminationNumber K ≤ 2^m * illuminationNumber B)

def savingsBounds (m k : ℕ) (P : Finset (Word m) → Prop) : Prop :=
  (∀ n : ℕ, ∀ B : Set (Euc n), ∀ K : Set (Euc n × Euc m), faceHyp k B K →
    ∀ G ⊆ B, IsCompact G → ∀ u, (∀ p ∈ G, Illuminates B u p) →
      ∀ D, P D → (∀ b ∈ D, ∀ p ∈ G, (p,cubeCorner b) ∉ K) → localSaving K G D) ∧
  (∀ n : ℕ, ∀ e : Euc n ≃ᵃ[ℝ] Euc n, ∀ K : Set (Euc n × Euc m), faceHyp k (e '' unitCube n) K →
    ∀ A : Finset (Word n × Word m), (∀ x ∈ A, (e (cubeCorner x.1),cubeCorner x.2) ∉ K) →
    (∀ v, separated 2 (Finset.univ.filter fun b => (b,v) ∈ A)) →
    (∀ b, P (fiberOmissions A b)) →
    illuminationNumber K + (∑ b, (fiberOmissions A b).card) ≤ 2^(n+m))

def rigidityRange (m k : ℕ) : Prop :=
  (k = 1 ∧ 3 ≤ m) ∨ (2 ≤ k ∧ 3*k < m) ∨ (m = 3*k ∧ 31 ≤ k) ∨
    ∃ s, shorteningCondition m k s

def obstructed (m k : ℕ) : Prop :=
  ∃ C : Set (Set (Euc m)), C.Finite ∧ C ⊆ faceFamily m k ∧
    (∀ F ∈ C, IsPolytope F ∧ IsConvexBody F) ∧
    ∀ V : Finset (Euc m), V.card ≤ 2^m → ¬ universal C V

def denseImage (K : Set (Euc n)) (d : ℕ) : Prop :=
  ∃ G : Euc n ≃ᵃ[ℝ] Euc n, G '' K ⊆ Q n ∧
    (Finset.univ.filter (fun w : Word n => signedVertex w ∉ G '' K)).card ≤ d

def centerNear (K : Set (Euc n)) : Prop :=
  ∃ G : Euc n ≃ᵃ[ℝ] Euc n, box 0 (1/Real.sqrt 2) ⊆ G '' K ∧ G '' K ⊆ Q n

def deficit (K : Set (Euc n)) : ℕ := 2^n - illuminationNumber K

def uniqueContainer (K P : Set (Euc n)) : Prop :=
  K ⊆ P ∧ IsParallelotope P ∧
    ∀ R : Set (Euc n), K ⊆ R → IsParallelotope R → R ≠ P → volume P < volume R

def productParallelotope (K : Set (Euc n × Euc m)) : Prop :=
  ∃ f : Euc (n+m) ≃ᵃ[ℝ] Euc n × Euc m, f '' unitCube (n+m) = K

def farWords (F : Set (Euc m)) (T : ℝ) :=
  Finset.univ.filter (fun w : Word m => ∀ x ∈ F, ∃ i, T ≤ |x i - signedVertex w i|)

def truncLists (m : ℕ) (a : ℝ) (V : Finset (Euc m)) : Prop :=
  universal {F | IsConvexBody F ∧ truncated m a ⊆ F ∧ F ⊆ Q m} V

def scaledCore (m : ℕ) (α δ : ℝ) : Set (Euc m) :=
  (fun x : Euc m => (1-δ) • x) '' truncated m α

def farBases (e : Euc n ≃ᵃ[ℝ] Euc n) (K : Set (Euc n × Euc m)) (T : ℝ) :=
  Finset.univ.filter fun b => (farWords (sliceAt K (e (cubeCorner b))) T).Nonempty

def cornerDistance (F : Set (Euc m)) (w : Word m) : ℝ :=
  Metric.infDist (signedVertex w).ofLp ((fun x : Euc m => x.ofLp) '' F)

def nonfullBases (e : Euc n ≃ᵃ[ℝ] Euc n) (K : Set (Euc n × Euc m)) :=
  Finset.univ.filter fun b => sliceAt K (e (cubeCorner b)) ⊂ Q m

def coordinatesOn (G : Euc n ≃ᵃ[ℝ] Euc n) (P : Set (Euc n)) : Prop :=
  G '' P = unitCube n

def capRange (p : ℝ) : Prop := 0 < p ∧ p ≤ (1-1/Real.sqrt 2)/2

def concentricFactors (K : Set (Euc n)) : Set ℝ :=
  {a | 0 < a ∧ ∃ G : Euc n ≃ᵃ[ℝ] Euc n, box 0 a ⊆ G '' K ∧ G '' K ⊆ Q n}

def concentricScale (K : Set (Euc n)) : ℝ := sSup (concentricFactors K)

def symmetricLevel (n : ℕ) (p : ℝ) : Set (Set (Euc n)) :=
  {K | IsConvexBody K ∧ IsCentrallySymmetric K ∧ cubeDistance K = (1-2*p)⁻¹}

def distanceLevel (n : ℕ) (p : ℝ) : Set (Set (Euc n)) :=
  {K | IsConvexBody K ∧ centerNear K ∧ (1-2*p)⁻¹ ≤ cubeDistance K}

def concentricLevel (n : ℕ) (p : ℝ) : Set (Set (Euc n)) :=
  {K | IsConvexBody K ∧ centerNear K ∧ concentricScale K ≤ 1-2*p}

def leastDeficit (C : Set (Set (Euc n))) : ℕ := sInf (deficit '' C)

def capConclusion (C : Set (Set (Euc n))) (p : ℝ) : Prop :=
  C.Nonempty ∧ (∃ K ∈ C, deficit K = leastDeficit C) ∧
    capCount n p ≤ 8 * leastDeficit C ∧ leastDeficit C ≤ 8 * capCount n p

def capRadius (n : ℕ) (p : ℝ) := ⌈(n:ℝ)*p⌉₊ - 1

def binaryEntropy (p : ℝ) : ℝ := binaryH p / Real.log 2

def entropyOrder (n : ℕ) (p : ℝ) : ℝ := (2:ℝ)^((n:ℝ) * binaryEntropy p) / Real.sqrt n

def capLog (t : ℝ) : ℝ := 1 - Real.log t

def capFactor (r : ℕ) (p δ : ℝ) : ℝ := min (r:ℝ) (capLog p / capLog δ)

def capScale (r : ℕ) (p δ : ℝ) : ℝ := min 1 (p + δ*capFactor r p δ)

def capEstimate (n : ℕ) (p : ℝ) : ℝ :=
  let r := capRadius n p
  if r = 0 then 1 else capScale r p (n*p-r) * hammingVolume n r

def capComparison (n : ℕ) (p : ℝ) (C : Set (Set (Euc n))) : Prop :=
  C.Nonempty ∧ (∃ K ∈ C, deficit K = leastDeficit C) ∧
  capEstimate n p ≤ 16 * 10^8 * (leastDeficit C:ℝ) ∧
  (leastDeficit C:ℝ) ≤ 8 * 10^8 * capEstimate n p

def transitionMax (n k : ℕ) := if k = n-1 then 2*n else 2*k

def outsideVertices (P K : Set (Euc n)) : Set (vertSet P) := {x | x.val ∉ K}

def cubeMisses (n k : ℕ) : Set ℕ :=
  {h | ∃ F : Set (Euc n), IsConvexBody F ∧ F ⊆ unitCube n ∧ deficit F = k ∧
    ((absent F).card:ℝ) ≤ (2:ℝ)^((606/1000:ℝ)*n) ∧ (absent F).card = h}

def intrinsicMisses (n k : ℕ) : Set ℕ :=
  {h | ∃ K P : Set (Euc n), IsConvexBody K ∧ centerNear K ∧ deficit K = k ∧
    uniqueContainer K P ∧ (outsideVertices P K).ncard = h}

def crossBall (n : ℕ) : Set (Euc n) := {x | ∑ i, |x i| ≤ 1}

def halfBand (K : Set (Euc n)) : Prop :=
  convexHull ℝ (box (0 : Euc n) (1/2) ∪ crossBall n) ⊆ K ∧ K ⊆ Q n ∩ thickHalf n 1

def axialCubes (n : ℕ) (a : ℝ) : Set (Euc n) :=
  {x | ∃ i : Fin n, ∃ t : ℝ, |t| = a ∧ x ∈ box (EuclideanSpace.single i t) (1/2)}

end

/-- Theorem 1.1. -/
theorem translated {n : ℕ} {K : Set (Euc n)} (hn : 1 ≤ n) (hK : IsConvexBody K)
    (z : Euc n) (hi : box z (2/3) ⊆ K) (ho : K ⊆ Q n) :
    hadwiger K := by sorry

/-- Theorem 1.1. -/
theorem distance_criterion {n : ℕ} {K : Set (Euc n)} (hn : 1 ≤ n) (hK : IsConvexBody K) :
    ((∃ (G : Euc n ≃ᵃ[ℝ] Euc n) (z : Euc n),
      box z (2/3) ⊆ G '' K ∧ G '' K ⊆ Q n) ↔ cubeDistance K ≤ 3/2) ∧
    (cubeDistance K ≤ 3/2 → hadwiger K) := by sorry

/-- Corollary 1.2. -/
theorem centered {n : ℕ} {K : Set (Euc n)} (hn : 1 ≤ n) (hK : IsConvexBody K)
    (hi : box (0 : Euc n) (2/3) ⊆ K) (ho : K ⊆ Q n) :
    hadwiger K := by sorry

/-- Theorem 1.3. -/
theorem half {n : ℕ} {K : Set (Euc n)} (hn : 1 ≤ n) (hK : IsConvexBody K)
    (hi : thickHalf n 0.29 ⊆ K) (ho : K ⊆ Q n) :
    hadwiger K := by sorry

/-- Theorem 1.3. -/
theorem half_translates {n : ℕ} {K : Set (Euc n)} (hn : 0 < n) (hK : IsConvexBody K)
    (hi : axialCubes n 0.29 ⊆ K) (ho : K ⊆ Q n) : hadwiger K := by sorry

/-- Proposition 5.1. -/
theorem half_distance_bound {n r : ℕ} {K : Set (Euc n)} (hn : 0 < n) (hK : IsConvexBody K) (h : halfBand K)
    (hr : 0 < r) :
    (cubeDistance K)⁻¹ ≤ 1/2 + (2:ℝ)^r/n + 2/r := by sorry

/-- Proposition 5.1. -/
theorem half_distance_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ K : Set (Euc n), IsConvexBody K → halfBand K →
      |cubeDistance K - 2| < ε := by sorry

/-- Examples following Proposition 5.1. -/
theorem half_examples_limit {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ sym : Prop, ∃ K : Set (Euc n),
      IsConvexBody K ∧ (IsCentrallySymmetric K ↔ sym) ∧
      K ⊆ Q n ∧ thickHalf n 0.316 ⊆ K ∧ |cubeDistance K - 2| < ε := by sorry

/-- Theorem 6.1. -/
theorem near_deficit {n : ℕ} {K : Set (Euc n)} (hn : 2 ≤ n) (hK : IsConvexBody K) (h : centerNear K) :
    illuminationNumber K + deficit K = 2^n ∧ (deficit K = 0 ↔ IsParallelotope K) := by sorry

/-- Theorem 6.1. -/
theorem common_affine {n : ℕ} {K : Set (Euc n)} (hn : 2 ≤ n) (hK : IsConvexBody K) (h : centerNear K)
    (hc : (n-1) * (2 * deficit K * hammingVolume n 5) <
      Nat.choose (n-1) ((15*(n-1)-1)/100)) :
    denseImage K (2 * deficit K * hammingVolume n 6) := by sorry

/-- Theorem 6.1. -/
theorem common_affine_large : ∀ᶠ n : ℕ in atTop, ∀ K : Set (Euc n), IsConvexBody K →
    centerNear K → (deficit K : ℝ) ≤ (2:ℝ)^((605/1000:ℝ)*n) →
    (n-1) * (2 * deficit K * hammingVolume n 5) <
        Nat.choose (n-1) ((15*(n-1)-1)/100) ∧
    (2:ℝ) * deficit K * hammingVolume n 6 ≤ (2:ℝ)^((606/1000:ℝ)*n) ∧
    denseImage K (2 * deficit K * hammingVolume n 6) := by sorry

/-- Theorem 6.2. -/
theorem intrinsic_graph : ∀ᶠ n : ℕ in atTop, ∀ K : Set (Euc n), IsConvexBody K →
    centerNear K → (deficit K:ℝ) ≤ (2:ℝ)^((605/1000:ℝ)*n) →
    ∃ P : Set (Euc n), uniqueContainer K P ∧
      deficit K ≤ (outsideVertices P K).ncard ∧
      (outsideVertices P K).ncard ≤ 2 * indepNumberOn (polytopeGraph P) (outsideVertices P K) ∧
      2 * indepNumberOn (polytopeGraph P) (outsideVertices P K) ≤ 8 * deficit K ∧
      ∀ H : Euc n ≃ᵃ[ℝ] Euc n, H '' K = K → H '' P = P := by sorry

/-- Theorem 6.3. -/
theorem cross_frame {n : ℕ} {K : Set (Euc n)} (hn : 2 ≤ n) (hK : IsConvexBody K) (ho : K ⊆ Q n)
    (hin : thickHalf n 0.316 ⊆ K)
    (hc : (n-1) * (2 * deficit K * hammingVolume n 5) <
      Nat.choose (n-1) ((20*(n-1)-1)/100)) :
    denseImage K (2 * deficit K * hammingVolume n 6) := by sorry

/-- Theorem 6.3. -/
theorem cross_intrinsic : ∀ᶠ n : ℕ in atTop, ∀ K : Set (Euc n), IsConvexBody K →
    K ⊆ Q n → thickHalf n 0.316 ⊆ K → (deficit K:ℝ) ≤ (2:ℝ)^((72/100:ℝ)*n) →
    ∃ (P : Set (Euc n)) (G : Euc n ≃ᵃ[ℝ] Euc n),
      uniqueContainer K P ∧ coordinatesOn G P ∧
      deficit K ≤ (absent (G '' K)).card ∧
      (absent (G '' K)).card ≤ 32 * deficit K ∧
      ((deficit K:ℝ) ≤ (2:ℝ)^((605/1000:ℝ)*n) →
        (absent (G '' K)).card ≤ 8 * deficit K) := by sorry

/-- Theorem 6.4. -/
theorem caps : ∀ᶠ n : ℕ in atTop, ∀ p, capRange p →
    capConclusion (symmetricLevel n p) p ∧ capConclusion (distanceLevel n p) p ∧
      capConclusion (concentricLevel n p) p := by sorry

/-- Corollary 8.4. -/
theorem subexponential : ∀ᶠ n : ℕ in atTop, ∀ K : Set (Euc n), IsConvexBody K →
    K ⊆ unitCube n → ((absent K).card:ℝ) ≤ (2:ℝ)^((606/1000:ℝ)*n) →
    (absent K).card ≤ 2 * maxSeparated 2 (absent K) ∧
    (2:ℝ)*maxSeparated 2 (absent K) ≤
      (2 + 500 * Real.log ((deficit K:ℝ)+1) / n) * deficit K := by sorry

/-- Theorem 8.5. -/
theorem sharp_transition : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k < n →
    IsGreatest (cubeMisses n k) (transitionMax n k) ∧
    IsGreatest (intrinsicMisses n k) (transitionMax n k) := by sorry

/-- Theorem 10.1. -/
theorem cap_formula : ∀ᶠ n : ℕ in atTop, ∀ p, capRange p →
    (capRadius n p = 0 → capCount n p = 1) ∧
    capEstimate n p ≤ 2 * 10^8 * (capCount n p:ℝ) ∧
    (capCount n p:ℝ) ≤ 10^8 * capEstimate n p ∧
    capComparison n p (symmetricLevel n p) ∧
    capComparison n p (distanceLevel n p) ∧
    capComparison n p (concentricLevel n p) := by sorry

/-- Corollary 10.3. -/
theorem cap_fixed {p : ℝ} (hp : capRange p) : ∀ᶠ n : ℕ in atTop,
    let V := (hammingVolume n (capRadius n p) : ℝ)
    let estimate := fun C : Set (Set (Euc n)) =>
      (p/768)*V ≤ leastDeficit C ∧ (leastDeficit C:ℝ) ≤ 8*V
    estimate (symmetricLevel n p) ∧ estimate (distanceLevel n p) ∧
    estimate (concentricLevel n p) ∧
    (p/16)*entropyOrder n p ≤ V ∧ V ≤ (4/p)*entropyOrder n p := by sorry

/-- Theorem 12.1. -/
theorem universal_growth {a : ℝ} (ha : 0 < a) :
    ((0.20 : ℝ) < alphaStar ∧ alphaStar < (1/4 : ℝ)) ∧
    (∃ t : ℝ, 0 ≤ t ∧ Real.exp (-t*a) / tiltZ t = rate a) ∧
    (∀ m : ℕ, 0 < m → ∃ D : Finset (Euc m), D.card = universalCount m a ∧ truncLists m a D) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      c * rate a ^m / m ≤ universalCount m a ∧
      (universalCount m a : ℝ) ≤ C * (m:ℝ)^3 * Real.log m * rate a ^m) ∧
    Tendsto (fun m : ℕ => (universalCount m a : ℝ)^((m:ℝ)⁻¹)) atTop (𝓝 (rate a)) ∧
    (rate a = 2 ↔ alphaStar ≤ a) := by sorry

/-- Theorem 12.1. -/
theorem universal_overhead {a : ℝ} (ha : alphaStar < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      (universalCount m a:ℝ) ≤ (2:ℝ)^m * (1 + Real.exp (-c*m)) ∧
      ∀ d : ℕ, 1 ≤ d → ∀ B : Set (Euc d), IsConvexBody B →
        ∀ K : Set (Euc d × Euc m), IsConvexBody K →
          B ×ˢ truncated m a ⊆ K → K ⊆ B ×ˢ Q m →
          (illuminationNumber K:ℝ) ≤ illuminationNumber B * (2:ℝ)^m * (1 + Real.exp (-c*m)) ∧
          (illuminationNumber B ≤ 2^d - 1 → (d:ℝ) * Real.log 2 ≤ c*m →
            illuminationNumber K < 2^(d+m)) := by sorry

/-- Theorem 12.2. -/
theorem exact_core {α : ℝ} (ha : alphaStar < α) (hu : α < 1) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, ∀ e : Euc n ≃ᵃ[ℝ] Euc n,
      ∀ K : Set (Euc n × Euc m), IsConvexBody K →
      (e '' unitCube n) ×ˢ truncated m α ⊆ K → K ⊆ (e '' unitCube n) ×ˢ Q m →
      illuminationNumber K + ((nonfullBases e K).card+1)/2 ≤ 2^(n+m) ∧
      illuminationNumber K ≤ 2^(n+m) ∧
      (illuminationNumber K = 2^(n+m) ↔ K = (e '' unitCube n) ×ˢ Q m) := by sorry

/-- Theorem 12.3. -/
theorem robust_distance {α : ℝ} (ha : alphaStar < α) (hu : α < 1) :
    (∀ (m : ℕ) (F : Set (Euc m)) (w : Word m) (T : ℝ), 0 < T → F.Nonempty →
      (w ∈ farWords F T ↔ T ≤ cornerDistance F w)) ∧
    ∃ δ T : ℝ, 0 < δ ∧ δ < T ∧ T < 1 ∧
      ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, ∀ e : Euc n ≃ᵃ[ℝ] Euc n,
      ∀ K : Set (Euc n × Euc m), IsConvexBody K →
      (e '' unitCube n) ×ˢ scaledCore m α δ ⊆ K → K ⊆ (e '' unitCube n) ×ˢ Q m →
      illuminationNumber K + ((farBases e K T).card+1)/2 ≤ 2^(n+m) ∧
      illuminationNumber K ≤ 2^(n+m) ∧
      (illuminationNumber K = 2^(n+m) ↔ productParallelotope K) := by sorry

/-- Remark 14.2. -/
theorem quarter_obstruction {m : ℕ} (hm : 5 ≤ m) :
    2^m < universalCount m (1/4) := by sorry

/-- Theorem 17.1. -/
theorem all_three {m k d : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hm : 3*k ≤ m)
    {B : Set (Euc d)} {K : Set (Euc d × Euc m)} (h : faceHyp k B K) :
    illuminationNumber K ≤ 2^m * illuminationNumber B := by sorry

/-- Theorem 17.1. -/
theorem diagonal_list {m k : ℕ} (hk : 1 ≤ k) (hm : 3*k < m) :
    (diagonals m).card = 2^m ∧ universal (faceFamily m k) (diagonals m) := by sorry

/-- Theorem 17.1. -/
theorem parity_list {m k : ℕ} (hk : 2 ≤ k) (hm : m = 3*k) (p : Fin m) :
    (∀ v : Word m, paritySign v = (-1:ℝ) ^ (Finset.univ.filter fun j => v j = true).card) ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0, universal (faceFamily m k) (Finset.univ.image (bias p ε)) ∧
      (Finset.univ.image (bias p ε)).card = 2^m := by sorry

/-- Corollary 17.2. -/
theorem planar_three {m k : ℕ} (hk : 1 ≤ k) (hm : 3*k ≤ m)
    {B : Set (Euc 2)} {K : Set (Euc 2 × Euc m)} (h : faceHyp k B K)
    (hp : ¬ IsParallelotope B) :
    illuminationNumber K ≤ 3*2^m ∧ 3*2^m < 2^(m+2) := by sorry

/-- Theorem 17.3. -/
theorem below_finite {m k s : ℕ} (hk : 1 ≤ k) (hc : shorteningCondition m k s) :
    (∃ V : Finset (Euc m), V.card = 2^m ∧ universal (faceFamily m k) V) ∧
    (∀ n, 1 ≤ n → ∀ B : Set (Euc n), ∀ K : Set (Euc n × Euc m), faceHyp k B K →
      illuminationNumber K ≤ 2^m * illuminationNumber B) := by sorry

/-- Theorem 17.3. -/
theorem below_threshold :
    ∃ ρ : ℝ, (ρ ∈ Set.Ioo (5/2) (13/5) ∧ shortThreshold ρ = 0) ∧
      (∀ t ∈ Set.Ioo (5/2) (13/5), shortThreshold t = 0 → t = ρ) ∧
      ∀ r₀ : ℝ, ρ < r₀ → ∃ N : ℕ, ∀ k ≥ N, ∀ m : ℕ, r₀ * (k:ℝ) ≤ m → belowConclusion m k := by sorry

/-- Theorem 17.3. -/
theorem below_thirteen_fifths :
    ∃ N : ℕ, ∀ k ≥ N, ∀ m : ℕ, 13/5 * (k:ℝ) ≤ m → belowConclusion m k := by sorry

/-- Theorem 17.4. -/
theorem ratio_obstruction {m k : ℕ} (hk : 1 ≤ k) (hm : 2*k < m) (hr : 3*m ≤ 7*k) :
    obstructed m k := by sorry

/-- Theorem 17.4. -/
theorem square_obstruction : obstructed 5 2 := by sorry

/-- Theorem 17.4. -/
theorem square_threshold {m : ℕ} (hm : 5 ≤ m) :
    (∃ V : Finset (Euc m), V.card = 2^m ∧ universal (faceFamily m 2) V) ↔ 6 ≤ m := by sorry

/-- Theorem 17.6. -/
theorem saving_above {m k : ℕ} (hk : 1 ≤ k) (hm : 3*k < m) : savingsBounds m k (fewNeighbors k) := by sorry

/-- Theorem 17.6. -/
theorem saving_finite {m k : ℕ} {s : ℕ} (hk : 1 ≤ k) (hc : shorteningCondition m k s) :
    savingsBounds m k (separated 5) := by sorry

/-- Theorem 17.6. -/
theorem saving_threshold :
    ∃ ρ : ℝ, (ρ ∈ Set.Ioo (5/2) (13/5) ∧ shortThreshold ρ = 0) ∧
      ∀ r₀ : ℝ, ρ < r₀ → ∃ N : ℕ, ∀ k ≥ N, ∀ m : ℕ, r₀ * (k:ℝ) ≤ m →
        savingsBounds m k (separated 5) ∧ 1 ≤ k ∧ rigidityRange m k := by sorry

/-- Theorem 17.6. -/
theorem saving_three {m k : ℕ} (hk : 31 ≤ k) (hm : m = 3*k) : savingsBounds m k (separated 5) := by sorry

/-- Theorem 17.6. -/
theorem prism_rigidity {m n k : ℕ} {B : Set (Euc n)} {K : Set (Euc n × Euc m)} (hn : 1 ≤ n) (hk : 1 ≤ k) (hr : rigidityRange m k)
    (hB : IsParallelotope B) (h : faceHyp k B K) :
    illuminationNumber K ≤ 2^(n+m) ∧
    (illuminationNumber K = 2^(n+m) ↔ K = B ×ˢ unitCube m) ∧
    (illuminationNumber K = 2^(n+m) ↔
      ∃ f : Euc (n+m) ≃ᵃ[ℝ] Euc n × Euc m, f '' unitCube (n+m) = K) := by sorry

/-- Theorem 23.1. -/
theorem open_lift {m n : ℕ} {K : Set (Euc n × Euc m)} {A : Finset (Word n × Word m)} (hm : 3 ≤ m) (e : Euc n ≃ᵃ[ℝ] Euc n) (hK : IsConvexBody K)
    (ho : K ⊆ (e '' unitCube n) ×ˢ unitCube m)
    (he : ∀ b : Word n, meetsOpenEdges (sliceAt K (e (cubeCorner b))))
    (ha : ∀ x ∈ A, (e (cubeCorner x.1),cubeCorner x.2) ∉ K) (hi : productIndependent A)
    (hn : ∀ b v, (b,v) ∉ A → hasNeighbor (fiberOmissions A b) v) :
    illuminationNumber K + A.card ≤ 2^(n+m) := by sorry

/-- Theorem 23.1. -/
theorem open_fiber_list {m : ℕ} {F : Set (Euc m)} {A : Finset (Word m)} (hm : 3 ≤ m) (hc : IsCompact F) (hv : Convex ℝ F)
    (ho : F ⊆ unitCube m) (he : meetsOpenEdges F) (ha : A ⊆ absent F)
    (hs : separated 2 A) (hn : ∀ v ∉ A, hasNeighbor A v) :
    ∃ D, positiveList F A D := by sorry

/-- Theorem 23.1. -/
theorem open_fiber {m : ℕ} {F : Set (Euc m)} {A : Finset (Word m)} (hm : 3 ≤ m) (hc : IsCompact F) (hv : Convex ℝ F)
    (ho : F ⊆ unitCube m) (he : meetsOpenEdges F) (ha : A ⊆ absent F)
    (hs : separated 2 A) (hn : ∀ v ∉ A, hasNeighbor A v) :
    illuminationNumber F + A.card ≤ 2^m := by sorry

/-- Theorem 23.2. -/
theorem coding_sandwich {m : ℕ} (hm : 3 ≤ m) :
    (∀ h a, (∃ S : Finset (Word m), codePair m h a S) ↔ a ≤ 2^(m-1) ∧ a ≤ h ∧ h ≤ 2*a) ∧
    (∀ h a, a ≤ 2^(m-1) → a ≤ h → h ≤ 2*a → finiteCoding (codePair m h a) a) ∧
    (∀ a, a ≤ 2^(m-1) → finiteCoding (codeAlpha m a) a) ∧
    (∀ h, h ≤ 2^m → finiteCoding (codeCount m h) ((h+1)/2)) ∧
    (∀ G : Finset (Word m) → Prop,
      G = allMissing m ∨ G = oneMissing m ∨ (∃ c, G = codeParity m c) →
      finiteCoding G (2^(m-1)) ∧
        (∀ k : ℕ, m = 2^k → edgeMaximum G = 2^(m-1) + 2^(m-1)/m ∧ m ∣ (2:ℕ)^(m-1))) := by sorry

/-- Theorem 23.2. -/
theorem coding_asymptotic {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
    (∀ h a, a ≤ 2^(m-1) → a ≤ h → h ≤ 2*a → relativeCorrection (codePair m h a) a ε) ∧
    (∀ a, a ≤ 2^(m-1) → relativeCorrection (codeAlpha m a) a ε) ∧
    (∀ h, h ≤ 2^m → relativeCorrection (codeCount m h) ((h+1)/2) ε) ∧
    (∀ G : Finset (Word m) → Prop,
      G = allMissing m ∨ G = oneMissing m ∨ (∃ c, G = codeParity m c) →
      |(edgeMaximum G:ℝ) - (2:ℝ)^(m-1) - (2:ℝ)^(m-1)/m| ≤ ε * ((2:ℝ)^(m-1)/m)) := by sorry

/-- Theorem 23.3. -/
theorem perfect_general_bounds {m : ℕ} {k : ℕ} (hk : 2 ≤ k) (h : m+1 = 2^k) (b : Bool) :
    edgeLimit m b (perfectLimit m b) := by sorry

/-- Theorem 23.3. -/
theorem perfect_exact :
    (edgeLimit 3 false 5 ∧ sharpEdges 3 5) ∧ (edgeLimit 7 false 72 ∧ sharpEdges 7 72) := by sorry

/-- Theorem 23.4. -/
theorem cuts_general {m : ℕ} {S : Finset (Word m)} {r : Word m → Coords m} (hm : 3 ≤ m) (hr : cutRadii S r) :
    illuminationNumber (cutBody S r) + cutSave S r = 2^m := by sorry

/-- Theorem 23.4. -/
theorem cuts_independent {m : ℕ} {S : Finset (Word m)} {r : Word m → Coords m} (hm : 3 ≤ m) (hr : cutRadii S r) (hs : separated 2 S) :
    illuminationNumber (cutBody S r) + S.card = 2^m + (cutBad S r).card := by sorry

/-- Theorem 23.4. -/
theorem cuts_all {m : ℕ} {r : Word m → Coords m} (hm : 3 ≤ m) (h : ∀ v i, 0 < r v i ∧ r v i < 1/2) :
    illuminationNumber (cutBody Finset.univ r) =
      2^(m-1) + parityMin (cutBad Finset.univ r) := by sorry

/-- Theorem 23.4. -/
theorem cuts_range {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    (∃ r : Word m → Coords m, (∀ v i, 0 < r v i ∧ r v i < 1/2) ∧
      illuminationNumber (cutBody Finset.univ r) = k) ↔
    2^(m-1) ≤ k ∧ k ≤ 2^(m-1) + codeSize (m-1) := by sorry

end NearCube
