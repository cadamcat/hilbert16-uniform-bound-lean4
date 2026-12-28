import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Arguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerEndpoint
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerProduct
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerSlow
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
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
/-! # The inner factor of the damped charge coefficients -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/- The inner part is the endpoint factor times the slow factor (`slowChargeInnerActual_eq`); multiply
their inner factors (`SlowChargeInner.exists_mul_link`). -/
/-- The inner factor of the damped charge coefficients at the finite outer anchors and its link to the
inner part at every anchor comparable to `|Q|`.
Source: `06-additive.tex:755–1020,1065–1089,1162–1176,1299–1335`. -/
theorem exists_slowChargeInner {S : AdditiveASpec}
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
    ∃ I : SlowChargeInner d r θ₀ α₀ room upper,
    ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
          ‖slowChargeInnerActual P upper ε n R q Q (additiveAComplexBoundedCLM C w) -
              I.inner R q (chargeArguments d q Q 0) w‖ ≤
            constant * Real.exp (-(decay * ‖Q‖)) := by
  intro d r room
  have hθ1 : 1 ≤ θ₀ := by linarith [le_max_left 1 L.geometry.threshold]
  have hr : 0 < r := by
    show 0 < additiveAChargeRadius (additiveASlowDenominator S)
    unfold additiveAChargeRadius; positivity
  obtain ⟨I₁, h₁⟩ := exists_slowChargeInnerEndpoint P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper n
  obtain ⟨ε₀, hε₀, hslow⟩ := exists_slowChargeInnerSlow P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper n
  refine ⟨ε₀, hε₀, fun ε hε hεε => ?_⟩
  obtain ⟨I₂, h₂⟩ := hslow ε hε hεε
  obtain ⟨I, hI⟩ := SlowChargeInner.exists_mul_link hr hθ1
    (fun q Q h R hR => chargeArguments_wide (additiveASlowDenominator_pos S) hθ1 upper h hR) h₁ h₂
  exact ⟨I, hI⟩

end Hilbert16.AdditiveA
