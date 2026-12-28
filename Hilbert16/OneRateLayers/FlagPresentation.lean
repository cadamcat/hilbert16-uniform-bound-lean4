import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
/-!
# Flag presentations and their first-index Taylor extraction

Along a flag substitution a primitive expression is presented as one analytic
function of finitely many small arguments and of the complex ordinary inputs.
Each small argument is a strict-small shift monomial `exp (-∑ ν_l Z_l)` in the
complex flag scales times a holomorphic ordinary factor. At band `j` the
arguments whose first index is smaller than `j` are Taylor-extracted: their
Taylor coefficients are evaluated with those arguments set to zero, every
later argument keeping its actual value, and the extracted shift
`exp (-∑_{l < j} ν_l Z_l)` is removed from each extracted power. The label of
prefix `α` collects the extracted powers whose shifts before `j` add up to
`α`.

Source: `07-regular.tex:478–509`; `06-additive.tex` (dispersal by first
indices).
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The first index of a nonzero exponent tuple (`m` for the zero tuple). -/
def flagFirstIndex (ν : Space m) : ℕ := by
  classical
  exact if h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 then Nat.find h else m

/-- The list of coordinate directions of a multi-index, each repeated with its
multiplicity. -/
def multiIndexList {p : ℕ} (β : Fin p → ℕ) : List (Fin p) :=
  (List.finRange p).flatMap fun t => List.replicate (β t) t

/-- The Taylor coefficient of order `β` in the small arguments of a function of
the small arguments and the ordinary inputs, at a point. -/
def smallTaylorCoeff {p : ℕ} (f : (Fin p → ℂ) × ComplexSpace n → ℂ)
    (y : (Fin p → ℂ) × ComplexSpace n) (β : Fin p → ℕ) : ℂ :=
  iteratedFDeriv ℂ (multiIndexList β).length f y
      (fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ComplexSpace n))) /
    ∏ t, ((β t).factorial : ℂ)

/-- The complex shift monomial `exp (-∑_{l ≥ j} ν_l Z_l)` of the nodes from `j` on. -/
def flagShiftFrom {C : RealFlagCoordinates F n b} (E : FlagChartExtension C) (j : ℕ)
    (ν : Space m) (x : ComplexSpace (n + k)) : ℂ :=
  Complex.exp (-∑ l : Fin m, if j ≤ l.val then (ν l : ℂ) * flagScales E x l else 0)

/-- A flag presentation over a chart extension: small arguments given by shift
exponents and holomorphic ordinary factors, and one analytic function of the
small arguments and the ordinary inputs on an open room. -/
structure FlagPresentation {C : RealFlagCoordinates F n b} (E : FlagChartExtension C) where
  count : ℕ
  exponent : Fin count → Space m
  exponent_positive : ∀ t, 0 < exponentOfCoordinates m (exponent t)
  ordinaryDomain : Set (ComplexSpace n)
  ordinaryDomain_open : IsOpen ordinaryDomain
  ordinaryDomain_chart : ordinaryDomain ⊆ E.domain
  factor : Fin count → ComplexSpace n → ℂ
  factor_analytic : ∀ t, AnalyticOnNhd ℂ (factor t) ordinaryDomain
  room : Set ((Fin count → ℂ) × ComplexSpace n)
  room_open : IsOpen room
  value : (Fin count → ℂ) × ComplexSpace n → ℂ
  analytic : AnalyticOnNhd ℂ value room

namespace FlagPresentation

variable {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/-- A small argument is extracted at band `j` when its first index is before `j`. -/
def Early (P : FlagPresentation E) (j : ℕ) (t : Fin P.count) : Prop :=
  flagFirstIndex (P.exponent t) < j

/-- The actual value of a small argument at a complex independent point. -/
def argument (P : FlagPresentation E) (t : Fin P.count) (x : ComplexSpace (n + k)) : ℂ :=
  flagShiftFrom E 0 (P.exponent t) x * P.factor t (complexOrdinaryPart x)

/-- The extracted power base of a small argument at band `j`: its shift from
node `j` on times its factor. -/
def shifted (P : FlagPresentation E) (j : ℕ) (t : Fin P.count) (x : ComplexSpace (n + k)) : ℂ :=
  flagShiftFrom E j (P.exponent t) x * P.factor t (complexOrdinaryPart x)

/-- The point of evaluation at band `j`: extracted arguments set to zero, later
arguments at their actual values. -/
def pointAt (P : FlagPresentation E) (j : ℕ) (x : ComplexSpace (n + k)) :
    (Fin P.count → ℂ) × ComplexSpace n := by
  classical
  exact (fun t => if P.Early j t then 0 else P.argument t x, complexOrdinaryPart x)

/-- A multi-index matches the prefix `α` at band `j`: it lives on the extracted
arguments and their shifts before `j` add up to `α`. -/
def Matches (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m) (α : Space j) (β : Fin P.count → ℕ) :
    Prop :=
  (∀ t, ¬ P.Early j t → β t = 0) ∧
    ∀ l : Fin j, ∑ t, (β t : ℝ) * P.exponent t ⟨l.val, lt_of_lt_of_le l.isLt hj⟩ = α l

/-- The extracted label function at band `j` and prefix `α`. -/
def extract (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (x : ComplexSpace (n + k)) : ℂ := by
  classical
  exact ∑ᶠ β : Fin P.count → ℕ, if P.Matches j hj α β then
    smallTaylorCoeff P.value (P.pointAt j x) β * ∏ t, P.shifted j t x ^ β t else 0

/-- The domain of the extraction at band `j`: ordinary part in the
presentation's ordinary domain and evaluation point in the room. -/
def extractDomain (P : FlagPresentation E) (j : ℕ) : Set (ComplexSpace (n + k)) :=
  {x | complexOrdinaryPart x ∈ P.ordinaryDomain ∧ P.pointAt j x ∈ P.room}

end FlagPresentation

end Hilbert16.OneRateLayers
