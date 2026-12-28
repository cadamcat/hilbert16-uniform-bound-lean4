import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Arguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterEndpoint
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterProduct
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterSlow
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
/-! # The outer series of the damped charge coefficients -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/- The outer part is the endpoint factor times the slow factor (`slowChargeOuterActual_eq`); multiply
their outer series (`SlowChargeOuter.exists_mul_link`). -/
/-- The anchor-free outer series of the damped charge coefficients and their link to the outer part at
every anchor comparable to `|Q|`. Source: `06-additive.tex:755–826,1065–1089,1162–1196,1279–1365`. -/
theorem exists_slowChargeOuter {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) (n : ℕ) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ O : SlowChargeOuter r θ₀ α₀ room upper,
    ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
          ‖slowChargeOuterActual P upper ε n R q Q (additiveAComplexBoundedCLM C w) -
              ∑ j ∈ Finset.range J, O.outer j q (chargeArguments d q Q) w * Q⁻¹ ^ j‖ ≤
            constant * Real.exp (-(decay * ‖Q‖)) := by
  intro d r room
  have hθ1 : 1 ≤ θ₀ := by linarith [le_max_left 1 L.geometry.threshold]
  obtain ⟨O₁, h₁⟩ := exists_slowChargeOuterEndpoint P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper n
  obtain ⟨ε₀, hε₀, hslow⟩ := exists_slowChargeOuterSlow P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper n
  refine ⟨ε₀, hε₀, fun ε hε hεε => ?_⟩
  obtain ⟨O₂, h₂⟩ := hslow ε hε hεε
  obtain ⟨O, hO⟩ := SlowChargeOuter.exists_mul_link
    (fun q Q h => (chargeArguments_wide (additiveASlowDenominator_pos S) hθ1 upper h
      (R := 0) (by positivity)).1) h₁ h₂
  exact ⟨O, hO⟩

end Hilbert16.AdditiveA
