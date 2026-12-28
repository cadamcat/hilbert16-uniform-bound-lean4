import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Arguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerConst
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerLateral
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerProduct
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Split
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The inner factor of the endpoint factor at the inner endpoint -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The inner factor of the endpoint factor at the inner endpoint.
Source: `06-additive.tex:285–316,696–726,978–1020,1065–1078`. -/
theorem exists_slowChargeInnerEndpoint {S : AdditiveASpec}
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
    ∃ I : SlowChargeInner d r θ₀ α₀ room upper,
      SlowChargeInnerLink s₀ I
        (fun _ q Q w => slowChargeInnerEndpoint L upper n q Q (additiveAComplexBoundedCLM C w)) := by
  intro d r room
  have hθ1 : 1 ≤ θ₀ := by linarith [le_max_left 1 L.geometry.threshold]
  have hr : 0 < r := by
    show 0 < additiveAChargeRadius (additiveASlowDenominator S)
    unfold additiveAChargeRadius; positivity
  have hargs : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → ∀ R : ℝ,
      R ≤ 4 * 2 * ‖Q‖ → chargeArguments d q Q ∈ Metric.ball 0 (2 * r) ∧
        ‖chargeArguments d q Q 0‖ ^ d * R < 128 * ‖q‖ := fun q Q h R hR =>
    chargeArguments_wide (additiveASlowDenominator_pos S) hθ1 upper h hR
  unfold slowChargeInnerEndpoint
  by_cases hs : S.sign = -1
  · simp only [hs, ite_true]
    obtain ⟨I₁, h₁⟩ := exists_lateralInner P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper true 0
    have hpow : ∀ k : ℕ, ∃ I : SlowChargeInner d r θ₀ α₀ room upper,
        SlowChargeInnerLink s₀ I (fun _ q Q w =>
          lateralInnerValue L true 0 upper ‖q‖ (2 * ‖Q‖)
            (passagePoint S (q, Q, additiveAComplexBoundedCLM C w) q)
            (additiveAComplexBoundedCLM C w).2.2.1 ^ k) := by
      intro k
      induction k with
      | zero =>
        simpa only [pow_zero] using
          (exists_slowChargeInner_one (d := d) (s₀ := s₀) (α₀ := α₀) (room := room) (upper := upper)
            hr hθ1)
      | succ k ih =>
        obtain ⟨I, hI⟩ := ih
        obtain ⟨I', hI'⟩ := SlowChargeInner.exists_mul_link hr hθ1 hargs hI h₁
        exact ⟨I', by simpa only [pow_succ] using hI'⟩
    simpa only [lateralInnerValue, ite_true] using hpow n
  · simp only [hs, ite_false]
    simpa only [lateralInnerValue, Bool.false_eq_true, ite_false] using
      exists_lateralInner P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper false n


end Hilbert16.AdditiveA
