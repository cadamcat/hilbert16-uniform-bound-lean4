import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyMirror
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerParam
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualEntryAnalytic
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualEntryAnchor
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualEntryBound
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualEntryFormal
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualEntryLink
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The fixed-right tails at the inner endpoint as parametric inner families -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom InnerValid chargeArguments)
open scoped BigOperators

/-- Every fixed-right tail of the residual transformation at the inner endpoint, with the state free in the state room, is a parametric
inner family linked to the tail at the actual inner endpoint of the dummy flow. Source: `06-additive.tex:1160–1176`. -/
theorem exists_residualInnerParam
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) (kind : Bool) (n : Fin S.right.count → ℕ) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let α₀ := additiveBChargeAngle0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    ∃ G : SlowChargeInnerParam d r θ₀ α₀ room upper,
      G.center = S.stateCenter ∧ G.radius = residualStateRadius A ∧
      G.formalRadius = 8 * r ∧
      (∀ R q z w u, G.inner R q z w u = residualInnerEntry T θ₀ kind n upper R q z (additiveBComplexBounded C w) u) ∧
      (∀ k z w u, G.innerFormal k z w u = residualInnerFormal A kind n k z (additiveBComplexBounded C w) u) ∧
      SlowChargeInnerParamLink s₀ G (fun R q Q w u => T.rightTail kind n upper ‖q‖ (16 * R)
        (passagePointB S q Q q (additiveBComplexBounded C w) u) (additiveBComplexBounded C w).2.2.1) := by
  intro d r θ₀ α₀ s₀ room
  have han := residualInnerEntry_analytic P hc' hcc Pc C upper kind n
  obtain ⟨G₁, hG₁, hbd⟩ := residualInnerEntry_bound P hc' hcc Pc C upper kind n
  obtain ⟨c, A', P', hc, hA', hP', hanc⟩ := residualInnerEntry_anchor P hc' hcc Pc C upper kind n
  obtain ⟨g, hg, hFan, hFbd, hFrem⟩ := residualInnerEntry_formal P hc' hcc Pc C upper kind n
  have hρ : 4 * r < 8 * r := by
    have : 0 < r := by
      show 0 < additiveBChargeRadius (additiveBDenominator S)
      unfold additiveBChargeRadius; positivity
    linarith
  obtain ⟨T₀, dc, cc, hdc, hcc', hlink⟩ := residualInnerEntry_link P hc' hcc Pc C upper kind n
  have hrad : 0 < residualStateRadius A := by
    unfold residualStateRadius
    exact half_pos A.formal.ordinaryRadius_positive
  have hGg : 1 ≤ max G₁ g := le_trans hG₁ (le_max_left _ _)
  refine ⟨{
    center := (S.stateCenter : ℂ)
    radius := residualStateRadius A
    radius_pos := hrad
    inner := fun R q z w u => residualInnerEntry T θ₀ kind n upper R q z (additiveBComplexBounded C w) u
    innerFormal := fun k z w u => residualInnerFormal A kind n k z (additiveBComplexBounded C w) u
    formalRadius := 8 * r
    formalRadius_gt := hρ
    gevrey := max G₁ g
    one_le_gevrey := hGg
    inner_analytic := han
    inner_bound := fun R q z w u hv hw hu => (hbd R q z w u hv hw hu).trans (le_max_left _ _)
    inner_anchor := ⟨c, A', P', hc, hA', hP', hanc⟩
    innerFormal_analytic := hFan
    innerFormal_bound := fun k z w u hz hw hu => (hFbd k z w u hz hw hu).trans (by
      gcongr
      exact le_max_right _ _)
    inner_formal := hFrem }, rfl, rfl, rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, ⟨T₀, dc, cc, hdc, hcc', hlink⟩⟩

end Hilbert16.AdditiveB
