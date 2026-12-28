import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerEntryAnalytic
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerEntryAnchor
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerEntryBound
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerEntryFormal
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerEntryInfinite
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerEntryLink
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # Inner factors of the lateral entries at the inner endpoint -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The fiber coefficients and the inverse fiber change at the inner endpoint have inner factors: the inner entries
(`innerEntry`) with their bounds, anchor stability, inner expansion and infinite-anchor jets.
Source: `06-additive.tex:666–726,773–787,978–1020,1065–1078`. -/
theorem exists_lateralInner {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) (inv : Bool) (m : ℕ) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    ∃ I : SlowChargeInner d r θ₀ α₀ room upper,
      SlowChargeInnerLink s₀ I (fun _ q Q w =>
        lateralInnerValue L inv m upper ‖q‖ (2 * ‖Q‖)
          (passagePoint S (q, Q, additiveAComplexBoundedCLM C w) q)
          (additiveAComplexBoundedCLM C w).2.2.1) := by
  intro d r room
  have han := innerEntry_analytic P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper inv m
  obtain ⟨G, hG, hbd⟩ := innerEntry_bound P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper inv m
  have hanc := innerEntry_anchor P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper inv m
  have hlink := innerEntry_link P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper inv m
  obtain ⟨F, ρ, g, hρ, hg, hFan, hFbd, hFrem⟩ :=
    innerEntry_formal P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper inv m
  obtain ⟨Ii, hIan, hIbd, hIinf, hIform⟩ :=
    innerEntry_infinite P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper inv m F ρ g hρ hg hFan hFbd hFrem
  have hGg : 1 ≤ max G g := le_trans hG (le_max_left _ _)
  refine ⟨{
    inner := fun R q z w => innerEntry L inv m upper R q z (additiveAComplexBoundedCLM C w)
    innerFormal := F
    innerInfinite := Ii
    formalRadius := ρ
    formalRadius_gt := hρ
    gevrey := max G g
    one_le_gevrey := hGg
    inner_analytic := han
    inner_bound := fun R q z w hq hqR hz hw hcap =>
      (hbd R q z w ⟨hq, hqR, hz, hcap⟩ hw).trans (le_max_left _ _)
    inner_anchor := hanc
    innerFormal_analytic := hFan
    innerFormal_bound := fun k z w hz hw => (hFbd k z w hz hw).trans (by
      gcongr
      exact le_max_right _ _)
    inner_formal := by
      obtain ⟨p₀, hp₀, h⟩ := hFrem
      refine ⟨p₀, hp₀, fun p hp hpp => ?_⟩
      obtain ⟨dc, cc, hdc, hcc', h'⟩ := h p hp hpp
      exact ⟨dc, cc, hdc, hcc', fun R q z w hq hqR hz hw hcap J hJ1 hJ2 =>
        h' R q z w ⟨hq, hqR, hz, hcap⟩ hw J hJ1 hJ2⟩
    innerInfinite_analytic := hIan
    innerInfinite_bound := hIbd
    inner_infinite := hIinf
    infinite_formal := hIform }, ?_⟩
  exact hlink

end Hilbert16.AdditiveA
