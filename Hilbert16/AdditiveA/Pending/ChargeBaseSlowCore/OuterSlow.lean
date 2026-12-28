import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Arguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterArguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterExp
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterSlowFormal
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterSlowSeries
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Split
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.Truncation
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The outer series of the slow factor at the outer endpoint -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/- The normalized slow increment at `W` is the truncated formal slope primitive there (`slowChargeIncrement_formal`),
which is the optimal truncation of an outer series (`exists_slopeFormal_outer`); exponentials of outer series are outer series
(`SlowChargeOuter.exists_exp_link`). -/
/-- The anchor-free outer series of the slow factor at the outer endpoint, for every small normalization
proportion `ε`. Source: `06-additive.tex:729–826,1079–1089,1162–1196`. -/
theorem exists_slowChargeOuterSlow {S : AdditiveASpec}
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
      SlowChargeOuterLink d s₀ O
        (fun R q Q w => slowChargeOuterSlow P upper ε n R q Q (additiveAComplexBoundedCLM C w)) := by
  intro d r room
  have hθ1 : 1 ≤ θ₀ := by linarith [le_max_left 1 L.geometry.threshold]
  have hargs : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper →
      chargeArguments d q Q ∈ Metric.ball 0 (2 * r) := fun q Q h =>
    (chargeArguments_wide (additiveASlowDenominator_pos S) hθ1 upper h (R := 0)
      (by positivity)).1
  obtain ⟨ε₀, hε₀, hA⟩ := slowChargeIncrement_formal P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper
  obtain ⟨O, p₀, hp₀, hB⟩ := exists_slopeFormal_outer P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper
  refine ⟨ε₀, hε₀, fun ε hε hεε => ?_⟩
  obtain ⟨p₁, hp₁, hA'⟩ := hA ε hε hεε
  have hlink : SlowChargeOuterLink d s₀ O (fun R q Q w =>
      slowChargeIncrement P upper ε R q Q (additiveAComplexBoundedCLM C w)
        (inverseAction (q, (additiveAComplexBoundedCLM C w).1, Q))) := by
    refine ⟨min p₀ p₁, lt_min hp₀ hp₁, fun p hp hpp => ?_⟩
    obtain ⟨T₁, d₁, C₁, hd₁, hC₁, h₁⟩ := hA' p hp (hpp.trans (min_le_right _ _))
    obtain ⟨T₂, d₂, C₂, hd₂, hC₂, h₂⟩ := hB p hp (hpp.trans (min_le_left _ _))
    refine ⟨max T₁ T₂, min d₁ d₂, C₁ + C₂, lt_min hd₁ hd₂, by positivity, ?_⟩
    intro q Q hqQ hT w hw R hR1 hR2 hqR J hJ1 hJ2
    have e1 := h₁ q Q hqQ (lt_of_le_of_lt (le_max_left _ _) hT) w hw R hR1 hR2 hqR J hJ1 hJ2
    have e2 := h₂ q Q hqQ (lt_of_le_of_lt (le_max_right _ _) hT) w hw J hJ1 hJ2
    have x1 : Real.exp (-(d₁ * ‖Q‖)) ≤ Real.exp (-(min d₁ d₂ * ‖Q‖)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)))
    have x2 : Real.exp (-(d₂ * ‖Q‖)) ≤ Real.exp (-(min d₁ d₂ * ‖Q‖)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)))
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add e1 e2).trans ?_)
    nlinarith
  obtain ⟨O', hO'⟩ := SlowChargeOuter.exists_exp_link hargs hlink ((n : ℂ) * slowChargeSign S)
  exact ⟨O', hO'⟩

end Hilbert16.AdditiveA
