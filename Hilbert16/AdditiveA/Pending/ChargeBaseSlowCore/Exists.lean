import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Arguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Factors
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FactorsOfParts
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Inner
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Outer
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Split
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # Existence of the outer and inner factors of the damped charge coefficients -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/- The coefficient splits at the anchor into its outer and inner parts
(`additiveAChargeCoefficient_eq_outer_mul_inner`); the outer series (`exists_slowChargeOuter`) and the inner
factor (`exists_slowChargeInner`) are taken at a common normalization proportion `ε`, and
`slowChargeFactors_of_parts` combines them. -/
/-- Outer and inner factors of every damped charge coefficient on each lateral determination.
Source: `06-additive.tex:729–1020,1065–1089,1162–1208,1279–1365`. -/
theorem exists_slowChargeFactors {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) (n : ℕ) :
    Nonempty (SlowChargeFactors (additiveASlowDenominator S)
      (additiveAChargeRadius (additiveASlowDenominator S)) θ₀ s₀ α₀
      (additiveAChargeRoom C κ
        (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
        (7 / 4 * (c' * P.parameterRadius)))
      upper (fun q Q w => additiveAChargeCoefficient L upper n q Q (additiveAComplexBoundedCLM C w))) := by
  obtain ⟨ε₁, hε₁, hO⟩ := exists_slowChargeOuter P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper n
  obtain ⟨ε₂, hε₂, hI⟩ := exists_slowChargeInner P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper n
  obtain ⟨O, hOlink⟩ := hO (min ε₁ ε₂) (lt_min hε₁ hε₂) (min_le_left _ _)
  obtain ⟨I, hIlink⟩ := hI (min ε₁ ε₂) (lt_min hε₁ hε₂) (min_le_right _ _)
  have hθ1 : 1 ≤ θ₀ := by linarith [le_max_left 1 L.geometry.threshold]
  exact slowChargeFactors_of_parts
    (Out := fun R q Q w =>
      slowChargeOuterActual P upper (min ε₁ ε₂) n R q Q (additiveAComplexBoundedCLM C w))
    (In := fun R q Q w =>
      slowChargeInnerActual P upper (min ε₁ ε₂) n R q Q (additiveAComplexBoundedCLM C w))
    (fun R q Q w => additiveAChargeCoefficient_eq_outer_mul_inner P upper (min ε₁ ε₂) n R q Q _)
    O I (fun q Q hqQ R hR => chargeArguments_wide (additiveASlowDenominator_pos S) hθ1 upper hqQ hR)
    hOlink hIlink

end Hilbert16.AdditiveA
