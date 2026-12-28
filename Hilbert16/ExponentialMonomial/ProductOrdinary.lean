import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundOrdinary
import Hilbert16.ExponentialMonomial.BandProduct
import Hilbert16.ExponentialMonomial.DependentPower
import Hilbert16.ExponentialMonomial.ExponentialOrdinary
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.UnitOrdinary
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.LocalExponentSupport
import Hilbert16.PacketCalculus.LocalIncrementAlgebra
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Ordinary representatives of a product of coefficient arrays

A product of coefficient arrays is the finite antidiagonal convolution.
Folding those products from the constant series `1` represents the product
of the later-rate units. The resulting function is identically zero when its
germ is zero, so it is the terminal datum of a depth-zero tail on that tree.
Source: 04-calculus.tex:337–350.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest
open Set
open scoped BigOperators

variable {m n k : ℕ} {b : Space n}

section

open Classical

/-- Convolution representative of a product of two coefficient arrays. -/
def seriesProductOrdinary (a c : CoefficientArray m (ComplexOrdinaryGerm b))
    (A : ∀ ν, OrdinaryCoefficient n b (a.coeff ν))
    (C : ∀ ν, OrdinaryCoefficient n b (c.coeff ν)) (ν : FlagExponent m) :
    OrdinaryCoefficient n b ((a * c).coeff ν) := by
  let s := Finset.antidiagonal a.toHahnSeries.isPWO_support
    c.toHahnSeries.isPWO_support ν
  let weight : FlagExponent m × FlagExponent m → ComplexOrdinaryGerm b :=
    fun p => a.coeff p.1 * c.coeff p.2
  refine ordinaryCoefficientRewrite ?_
      (ordinaryCoefficientSum (ι := {p // p ∈ s}) (c := fun p => weight p.val)
        (fun p => ordinaryCoefficientMul (A p.val.1) (C p.val.2)))
  rw [CoefficientArray.coeff_mul]
  exact Finset.sum_coe_sort (s := s) (f := weight)

/-- The constant series `1` is the function `1` at exponent zero and the zero
function elsewhere. -/
def unitSeriesOrdinary (ν : FlagExponent m) :
    OrdinaryCoefficient n b
      ((1 : CoefficientArray m (ComplexOrdinaryGerm b)).coeff ν) :=
  if h : ν = 0 then
    ordinaryCoefficientRewrite (by
      rw [CoefficientArray.coeff_one, h]
      rw [ite_eq_left rfl]) ordinaryOne
  else
    ordinaryCoefficientRewrite (by
      rw [CoefficientArray.coeff_one, ite_eq_right h]) ordinaryZero

/-- Fold ordinary representatives across a list of coefficient arrays. -/
def foldProductOrdinary (acc : CoefficientArray m (ComplexOrdinaryGerm b))
    (A : ∀ ν, OrdinaryCoefficient n b (acc.coeff ν)) :
    (factors : List (CoefficientArray m (ComplexOrdinaryGerm b))) →
    (∀ a, a ∈ factors → ∀ ν, OrdinaryCoefficient n b (a.coeff ν)) →
    (ν : FlagExponent m) →
    OrdinaryCoefficient n b
      ((factors.foldl (fun x y => x * y) acc).coeff ν)
  | [], _, ν => A ν
  | a :: rest, R, ν =>
    foldProductOrdinary (acc * a)
      (fun μ => seriesProductOrdinary acc a A
        (R a (List.mem_cons_self (a := a) (l := rest))) μ)
      rest
      (fun c hc => R c (List.mem_cons_of_mem a hc))
      ν

/-- The folded product, identically zero when the product germ is zero. -/
def coefficientProductOrdinary
    (factors : List (CoefficientArray m (ComplexOrdinaryGerm b)))
    (R : ∀ a, a ∈ factors → ∀ ν, OrdinaryCoefficient n b (a.coeff ν))
    (ν : FlagExponent m) :
    OrdinaryCoefficient n b
      ((factors.foldl (fun x y => x * y)
        (1 : CoefficientArray m (ComplexOrdinaryGerm b))).coeff ν) :=
  ordinaryVanish
    (foldProductOrdinary (1 : CoefficientArray m (ComplexOrdinaryGerm b))
      unitSeriesOrdinary factors R ν)

theorem coefficientProductOrdinary_zero
    (factors : List (CoefficientArray m (ComplexOrdinaryGerm b)))
    (R : ∀ a, a ∈ factors → ∀ ν, OrdinaryCoefficient n b (a.coeff ν))
    (ν : FlagExponent m)
    (h : (factors.foldl (fun x y => x * y)
      (1 : CoefficientArray m (ComplexOrdinaryGerm b))).coeff ν = 0)
    (x : ComplexSpace n) :
    (coefficientProductOrdinary factors R ν).value x = 0 :=
  ordinaryVanish_zero
    (foldProductOrdinary (1 : CoefficientArray m (ComplexOrdinaryGerm b))
      unitSeriesOrdinary factors R ν) h x

/-- The same fold indexed by bands, matching the packet-tree product. -/
def indexedProductOrdinary (acc : CoefficientArray m (ComplexOrdinaryGerm b))
    (A : ∀ ν, OrdinaryCoefficient n b (acc.coeff ν))
    (factor : Fin m → CoefficientArray m (ComplexOrdinaryGerm b))
    (R : ∀ j, ∀ ν, OrdinaryCoefficient n b ((factor j).coeff ν)) :
    (js : List (Fin m)) → (ν : FlagExponent m) →
    OrdinaryCoefficient n b
      ((js.foldl (fun acc j => acc * factor j) acc).coeff ν)
  | [], ν => A ν
  | j :: rest, ν =>
    indexedProductOrdinary (acc * factor j)
      (fun μ => seriesProductOrdinary acc (factor j) A (R j) μ)
      factor R rest ν

/-- Representative of one coefficient of the product of every band unit. -/
def bandUnitProductOrdinary (F : FlagSignature m k) (γ : Space m)
    (scaleCoeff : (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : (j : Fin m) → LaterRate j → LocalIncrement j b)
    (R : ∀ j ν, OrdinaryCoefficient n b
      ((bandCorrectionUnit F γ j (scaleCoeff j) (backgroundDifference j)).coeff ν))
    (sign : Bool) (ν : FlagExponent m) :
    OrdinaryCoefficient n b
      (((bandProductTree F γ scaleCoeff backgroundDifference).array sign).coeff ν) :=
  ordinaryVanish (ordinaryCoefficientRewrite (by
    rw [bandProductTree_array])
    (indexedProductOrdinary (1 : CoefficientArray m (ComplexOrdinaryGerm b))
      unitSeriesOrdinary
      (fun j => bandCorrectionUnit F γ j (scaleCoeff j) (backgroundDifference j))
      R (List.finRange m) ν))

theorem bandUnitProductOrdinary_zero (F : FlagSignature m k) (γ : Space m)
    (scaleCoeff : (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : (j : Fin m) → LaterRate j → LocalIncrement j b)
    (R : ∀ j ν, OrdinaryCoefficient n b
      ((bandCorrectionUnit F γ j (scaleCoeff j) (backgroundDifference j)).coeff ν))
    (sign : Bool) (ν : FlagExponent m)
    (h : ((bandProductTree F γ scaleCoeff backgroundDifference).array sign).coeff ν = 0)
    (x : ComplexSpace n) :
    (bandUnitProductOrdinary F γ scaleCoeff backgroundDifference R sign ν).value x = 0 :=
  ordinaryVanish_zero _ h x

/-- Depth-zero tail whose leaves are the band-unit product. The root, when it
is shorter than a leaf, is the constant function `1`. -/
def bandProductTail (Tag : Type) (F : FlagSignature m k) (γ : Space m)
    (scaleCoeff : (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : (j : Fin m) → LaterRate j → LocalIncrement j b)
    (R : ∀ j ν, OrdinaryCoefficient n b
      ((bandCorrectionUnit F γ j (scaleCoeff j) (backgroundDifference j)).coeff ν)) :
    LaterTailAtlas Tag F n b 0 :=
  seriesTail Tag F (bandProductTree F γ scaleCoeff backgroundDifference)
    (fun sign ν =>
      bandUnitProductOrdinary F γ scaleCoeff backgroundDifference R sign
        (exponentOfCoordinates m ν))
    (fun sign ν h =>
      bandUnitProductOrdinary_zero F γ scaleCoeff backgroundDifference R sign
        (exponentOfCoordinates m ν) h)
    1

theorem bandProductTail_root (Tag : Type) (F : FlagSignature m k) (γ : Space m)
    (scaleCoeff : (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : (j : Fin m) → LaterRate j → LocalIncrement j b)
    (R : ∀ j ν, OrdinaryCoefficient n b
      ((bandCorrectionUnit F γ j (scaleCoeff j) (backgroundDifference j)).coeff ν))
    (hm : m ≠ 0) (sign : Bool) (r : Tag) (x : ComplexSpace (n + k)) :
    ((bandProductTail Tag F γ scaleCoeff backgroundDifference R).raw sign
      (PacketLabel.root m)).value r x = 1 := by
  unfold bandProductTail
  exact seriesTail_root_value Tag F
    (bandProductTree F γ scaleCoeff backgroundDifference)
    (fun sign ν =>
      bandUnitProductOrdinary F γ scaleCoeff backgroundDifference R sign
        (exponentOfCoordinates m ν))
    (fun sign ν h =>
      bandUnitProductOrdinary_zero F γ scaleCoeff backgroundDifference R sign
        (exponentOfCoordinates m ν) h)
    1 hm sign r x

/-- One band unit, read from representatives of its outer scale and its
background increment. -/
def rateBandRep (F : FlagSignature m k) (γ : Space m)
    (scaleCoeff : (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (outerRep : ∀ (j : Fin m) (i : LaterRate j) (ν : FlagExponent m),
      OrdinaryCoefficient n b ((monomialOuterScale F j i (scaleCoeff j i)).coeff ν))
    (backgroundDifference : (j : Fin m) → LaterRate j → LocalIncrement j b)
    (backgroundRep : ∀ (j : Fin m) (i : LaterRate j) (ν : FlagExponent m),
      OrdinaryCoefficient n b (((backgroundDifference j) i).array.coeff ν))
    (j : Fin m) (ν : FlagExponent m) :
    OrdinaryCoefficient n b
      ((bandCorrectionUnit F γ j (scaleCoeff j) (backgroundDifference j)).coeff ν) :=
  rateUnitOrdinary (j := j) F γ
    (fun i => monomialOuterScale F j i (scaleCoeff j i))
    (fun i μ hμ => monomialOuterScale_zeroThrough F j i (scaleCoeff j i) μ hμ)
    (fun i μ => outerRep j i μ)
    (backgroundDifference j)
    (fun i μ => backgroundRep j i μ)
    ν

/-- The band-unit product when each factor is the descending rate unit. -/
def rateBandProductOrdinary (F : FlagSignature m k) (γ : Space m)
    (scaleCoeff : (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (outerRep : ∀ (j : Fin m) (i : LaterRate j) (ν : FlagExponent m),
      OrdinaryCoefficient n b ((monomialOuterScale F j i (scaleCoeff j i)).coeff ν))
    (backgroundDifference : (j : Fin m) → LaterRate j → LocalIncrement j b)
    (backgroundRep : ∀ (j : Fin m) (i : LaterRate j) (ν : FlagExponent m),
      OrdinaryCoefficient n b (((backgroundDifference j) i).array.coeff ν))
    (sign : Bool) (ν : FlagExponent m) :
    OrdinaryCoefficient n b
      (((bandProductTree F γ scaleCoeff backgroundDifference).array sign).coeff ν) :=
  bandUnitProductOrdinary F γ scaleCoeff backgroundDifference
    (fun j μ =>
      rateBandRep F γ scaleCoeff outerRep backgroundDifference backgroundRep j μ)
    sign ν

/-- The depth-zero tail of that instantiated product. -/
def rateBandTail (Tag : Type) (F : FlagSignature m k) (γ : Space m)
    (scaleCoeff : (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (outerRep : ∀ (j : Fin m) (i : LaterRate j) (ν : FlagExponent m),
      OrdinaryCoefficient n b ((monomialOuterScale F j i (scaleCoeff j i)).coeff ν))
    (backgroundDifference : (j : Fin m) → LaterRate j → LocalIncrement j b)
    (backgroundRep : ∀ (j : Fin m) (i : LaterRate j) (ν : FlagExponent m),
      OrdinaryCoefficient n b (((backgroundDifference j) i).array.coeff ν)) :
    LaterTailAtlas Tag F n b 0 :=
  bandProductTail Tag F γ scaleCoeff backgroundDifference
    (fun j μ =>
      rateBandRep F γ scaleCoeff outerRep backgroundDifference backgroundRep j μ)

end

#print axioms seriesProductOrdinary
#print axioms unitSeriesOrdinary
#print axioms foldProductOrdinary
#print axioms coefficientProductOrdinary
#print axioms coefficientProductOrdinary_zero
#print axioms indexedProductOrdinary
#print axioms bandUnitProductOrdinary
#print axioms bandUnitProductOrdinary_zero
#print axioms bandProductTail
#print axioms bandProductTail_root
#print axioms rateBandRep
#print axioms rateBandProductOrdinary
#print axioms rateBandTail

end Hilbert16.ExponentialMonomial
