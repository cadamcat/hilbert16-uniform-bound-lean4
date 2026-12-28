import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Split
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.Truncation
import Hilbert16.Blueprint.PrimitiveModels
/-! # Truncations of the formal slope primitive at the anchor and at the inner endpoint -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : AdditiveASpec}

/-- The formal slope primitive truncated at order `J` at the real point `R`, relative to the inner clock `q`
(`slowChargeNormalization P ε R q a` is the order `max 1 ⌊ε R⌋`). -/
def slopeTruncAt {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) (J : ℕ) (R : ℝ) (q : ℂ)
    (x : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) : ℂ :=
  (P.formal 1 (fun _ => .slope) (fun _ => 0)).truncation 0 1 J
    (principalFormalArguments S q (R : ℂ) x) (Real.log R : ℂ) (Complex.log q)

/-- The coefficient of `q⁻¹ ^ j` of the formal slope primitive at the inner endpoint (`L = 0`, clock `q`). -/
def innerFormalSlope {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) (j : ℕ) (z : ℂ) (y : AdditiveABoundedPoint S) : ℂ :=
  ((P.formal 1 (fun _ => .slope) (fun _ => 0)).polynomial 0 1 j (innerFormalArguments S z y)).coeff 0

theorem slowChargeNormalization_eq {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) (ε R : ℝ) (q : ℂ)
    (x : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) :
    slowChargeNormalization P ε R q x = slopeTruncAt P (max 1 ⌊ε * R⌋₊) R q x := rfl

end Hilbert16.AdditiveA
