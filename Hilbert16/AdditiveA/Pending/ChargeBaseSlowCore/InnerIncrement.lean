import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrAnalytic
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrEstimates
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrInfinite
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrLink
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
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
/-! # The normalized slow increment at the inner endpoint -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The normalized slow increment at the inner endpoint has an inner factor for every small normalization proportion.
Source: `06-additive.tex:729–1020`. -/
theorem exists_innerIncrement {S : AdditiveASpec}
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
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ I : SlowChargeInner d r θ₀ α₀ room upper,
      SlowChargeInnerLink s₀ I (fun R q Q w =>
        slowChargeIncrement P upper ε R q Q (additiveAComplexBoundedCLM C w) q) := by
  intro d r room
  obtain ⟨ε₀, hε₀, hest⟩ := incrEntry_estimates P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun ε hε hεε => ?_⟩
  obtain ⟨⟨G, hG, hbd⟩, hanc, F, ρ, g, hρ, hg, hFan, hFbd, hFrem⟩ :=
    hest ε hε (hεε.trans (min_le_left _ _))
  have han := incrEntry_analytic P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper ε
  have hlink := incrEntry_link P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper ε
  obtain ⟨Ii, hIan, hIbd, hIinf, hIform⟩ :=
    incrEntry_infinite P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper ε F ρ g hε (hεε.trans (min_le_right _ _)) hρ hg
      ⟨G, hG, hbd⟩ hFan hFbd hanc hFrem
  have hGg : 1 ≤ max G g := le_trans hG (le_max_left _ _)
  refine ⟨{
    inner := fun R q z w => incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w)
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
