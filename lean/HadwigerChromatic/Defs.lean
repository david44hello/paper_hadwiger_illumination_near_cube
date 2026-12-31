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

end NearCube

namespace HadwigerChromatic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def AreCompatible (K : Set E) (x y : E) : Prop :=
  ∃ u : E, Illuminates K u x ∧ Illuminates K u y

def AreAntipodal (K : Set E) (x y : E) : Prop :=
  x ∈ K ∧ y ∈ K ∧ ∃ f : E →ₗ[ℝ] ℝ, f x < f y ∧ ∀ z ∈ K, f x ≤ f z ∧ f z ≤ f y

def IsOutwardNormal (K : Set E) (z : E) (f : E →ₗ[ℝ] ℝ) : Prop :=
  z ∈ K ∧ f ≠ 0 ∧ ∀ y ∈ K, f y ≤ f z

end HadwigerChromatic
