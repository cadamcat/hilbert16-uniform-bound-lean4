import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterArguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterSlowResonant
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterSlowSeriesOf
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.Truncation
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The formal slope primitive at the outer endpoint as an outer series -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The truncated formal slope primitive at the outer endpoint, in the small arguments, is the optimal `Q⁻¹`
truncation of an outer series.
From the resonant factor (`exists_slope_resonant_factor`) by `exists_slopeFormal_outer_of_factor`. Write `B_j X = polynomial 0 1 j X`, of log degree `≤ 1` (`log_degree`), `X = outerArguments ζ y`,
`U' = outerUnit ζ y`, `ℓ = log U'`. With `log W - log q = (log Q - log q) + ℓ`, `ζ 0^d = q/Q`, `ζ 1 = ζ 0 (log Q - log q)`
(`chargeArguments`, at the actual arguments): for `j ≥ 1`, `Q^{-j} (log Q - log q) = Q^{-(j-1)} q⁻¹ ζ 0^{d-1} ζ 1`; for `j = 0`,
`(B_0 X).coeff 1 · (log Q - log q) = h ζ w · ζ 1` (`exists_slope_resonant_factor`). Define
`outer 0 q ζ w := (B_0 X).coeff 0 + h ζ w ζ 1 + (B_0 X).coeff 1 ℓ + q⁻¹ ζ 0^{d-1} ζ 1 U'^{-1} (B_1 X).coeff 1` and for `j ≥ 1`
`outer j q ζ w := U'^{-j} ((B_j X).coeff 0 + (B_j X).coeff 1 ℓ) + q⁻¹ ζ 0^{d-1} ζ 1 U'^{-(j+1)} (B_{j+1} X).coeff 1`;
`outerFormal j 0` and `outerFormal j 1` the two parts, `outerFormal j k = 0` for `k ≥ 2`; `formalRadius := 6 r`. Analytic in
`(q, ζ, w)` (`FormalSlowPrimitives.analytic` composed with `outerArguments_analytic`, `outerArguments_slopeRoom`), Gevrey
`G^{j+1} j!` (`FormalSlowPrimitives.gevrey`, `‖U'⁻¹‖ ≤ 8/7`, `|ℓ| ≤ 1/4`, `‖q⁻¹‖ ≤ 1`, `(j+1)! ≤ 2^j j!`), `outer_formal` exact
for `J ≥ 2`. The truncation `(…).truncation 0 1 J X (log Q + ℓ) (log q)` (`FormalSlowPrimitives.truncation`, word degree `0`)
equals `∑_{j<J} Q^{-j} outer j` minus the last shifted term `Q^{-(J-1)} q⁻¹ ζ 0^{d-1} ζ 1 U'^{-J} (B_J X).coeff 1`, which is
`≤ C G^{J+1} J! ‖Q‖^{-(J-1)} ≤ C' e^{-c ‖Q‖}` in the window `J ≤ p ‖Q‖`, `p ≤ 1/(2G)`. `T := 1`.
Source: `06-additive.tex:743–765,1079–1089,1162–1196`. -/
theorem exists_slopeFormal_outer {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    ∃ O : SlowChargeOuter r θ₀ α₀ room upper, ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ → ∀ w ∈ room,
      ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
        ‖(P.formal 1 (fun _ => .slope) (fun _ => 0)).truncation 0 1 J
                (outerArguments S (chargeArguments d q Q) (additiveAComplexBoundedCLM C w))
                (Complex.log Q + Complex.log (outerUnit S (chargeArguments d q Q) (additiveAComplexBoundedCLM C w)))
                (Complex.log q) -
            ∑ j ∈ Finset.range J, O.outer j q (chargeArguments d q Q) w * Q⁻¹ ^ j‖ ≤
          constant * Real.exp (-(decay * ‖Q‖)) := by
  obtain ⟨h, M, hM, hh_an, hh_bd, hh⟩ :=
    exists_slope_resonant_factor P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper
  exact exists_slopeFormal_outer_of_factor P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper h M hM hh_an hh_bd hh

end Hilbert16.AdditiveA
