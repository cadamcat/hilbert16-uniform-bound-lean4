import Hilbert16.AdditiveA.ChargeSeries
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Split
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.PrimitiveModels
/-! # The normalized slow increment at the inner point -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : AdditiveASpec}

/-- The amplitudes relative to the actual inner clock `q`: positive `χ_j z^{d e_j} q^{-e_j}`, negative `χ_j`, correction `δ`,
ordinary parameters `η` (the canonical formal normalization refers to this clock). -/
def innerUnitAmplitudes (S : AdditiveASpec) (q z : ℂ) (y : AdditiveABoundedPoint S) :
    ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append
    (fun j : Fin S.slow.count => y.2.1 j * (if S.slow.exponent j < 0 then 1
      else z ^ innerPositivePower S j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)))
    (fun _ : Fin 1 => y.1)) y.2.2.2

/-- The normalized slow increment at the inner point `(q/2, q)` and the moduli of the anchor `R`: the slow part of the
canonical slope primitive (correction `2 δ` at the inner clock `q/2`, i.e. `δ q`) at `q` minus at `R`, plus the normalization at
`R` relative to the actual inner clock `q` (the canonical resonant constants depend on the reference clock). -/
def incrValue {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) (upper : Bool) (ε : ℝ) (q₀ R₀ R : ℝ) (q z : ℂ)
    (y : AdditiveABoundedPoint S) : ℂ :=
  slowPrimitivePart S (canonicalPrimitive L upper q₀ R₀) (2 * y.1) (q / 2) (innerPoint S q z y) -
    slowPrimitivePart S (canonicalPrimitive L upper q₀ R₀) (2 * y.1) (q / 2)
      (q / 2, (R : ℂ), innerAmplitudes S q z y) +
    slowChargeNormalization P ε R q (innerUnitAmplitudes S q z y)

/-- The normalized slow increment at the inner and outer moduli of the anchor `R`. -/
def incrEntry {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) (upper : Bool) (ε : ℝ) (R : ℝ) (q z : ℂ)
    (y : AdditiveABoundedPoint S) : ℂ :=
  incrValue P upper ε (innerModulus L q R) (innerOuterModulus L R) R q z y

end Hilbert16.AdditiveA
