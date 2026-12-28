import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedSourceCoefficients
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.DisplayedSourcePoints
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.ExponentialMonomial.FormulaBaseSources
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Indexed products retaining every original source identity -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Source products are indexed by the exact original expression position
and base source position. One point realization is shared by all coefficients.
Source: 03-separation.tex:174–205; 04-calculus.tex:407–452. -/
structure DisplayedIndexedSources {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
    {ι : Type} {A : ControlledPacketTests F b Q ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : UniformPacketBounds A E)
    (i : ι) (sign : Bool) (band : Fin m) (alpha : Space band.val)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k))
    (D : FormulaBaseSourceData B i sign band
      (formulaSourceExpansion (sourceDisplayedFormula C gamma sign band alpha) word) direction)
    (points : ∀ (z : ℂ), z ∈ displayedSourcePaidRegion (C := C) (γ := gamma) (σ := scaleCoeff)
          (ρ := scaleRep) (R := R) (T := A.test i) B.threshold sign band alpha →
      DisplayedSourcePointData (E i) gamma sign band alpha z)
    (H : RateThreshold m) (lambda K : ℝ) where
  /-- Every literal original index supplies one displayed source product.
  Source: 04-calculus.tex:407–452. -/
  source : D.Index → PacketSource
    (displayedEvaluationOfBase F C gamma scaleCoeff scaleRep h_src (E i)) sign band H
  /-- The original cutoff or join mechanism is retained exactly.
  Source: 03-separation.tex:174–205; 04-calculus.tex:407–452. -/
  mechanism : ∀ q, (source q).mechanism =
    displayedMechanism F C gamma scaleCoeff scaleRep (D.baseIndex q).term.mechanism
  /-- The value is the literal coefficient times that original base source.
  Source: 04-calculus.tex:407–452. -/
  value : ∀ q, (source q).value = D.value
    (displayedSourceCoefficient (E i) gamma sign band alpha points word) q
  /-- The original source cost is unchanged as a function.
  Source: 03-separation.tex:174–205; 04-calculus.tex:407–452. -/
  cost : ∀ q, (source q).cost = (D.baseIndex q).term.cost
  /-- The original positive lower comparison is unchanged.
  Source: 03-separation.tex:187–205; 04-calculus.tex:407–452. -/
  costLower : ∀ q, (source q).costLower = (D.baseIndex q).term.costLower
  /-- Each exact original precision is multiplied by the same fraction.
  Source: 04-calculus.tex:407–452. -/
  precision : ∀ q, (source q).precision = lambda * (D.baseIndex q).term.precision
  /-- Each exact original prefactor pays the same coefficient constant.
  Source: 04-calculus.tex:407–452. -/
  prefactor : ∀ q, (source q).prefactor = (D.baseIndex q).term.prefactor * Real.exp K

end Hilbert16.ExponentialMonomial
