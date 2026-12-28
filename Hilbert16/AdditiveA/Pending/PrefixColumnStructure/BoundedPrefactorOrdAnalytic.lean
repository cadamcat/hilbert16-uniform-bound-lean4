import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Analyticity of the ordinary bounded prefactors -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A logarithmic choice factor is analytic at each point of the chart domain: `none`
gives the constant one, and `some v` gives either zero or a constant times the
exponential of the background coordinate `v`. -/
private lemma analyticAt_logChoiceOrd_of_domain (E : FlagChartExtension D) (uLead : Fin m)
    (o : Option (Fin m)) {w : ComplexSpace n} (hw : w ∈ E.domain) :
    AnalyticAt ℂ (fun z => logChoiceOrd E uLead z o) w := by
  cases o with
  | none => exact analyticAt_const
  | some v =>
    by_cases hv : F.coefficient uLead v ≠ 0
    · have heq : (fun z : ComplexSpace n => logChoiceOrd E uLead z (some v)) =
          fun z => (F.coefficient uLead v : ℂ) * Complex.exp (E.background z v) := by
        funext z
        simp only [logChoiceOrd, ite_eq_left hv]
      rw [heq]
      exact analyticAt_const.mul (E.background_analytic v w hw).cexp
    · have heq : (fun z : ComplexSpace n => logChoiceOrd E uLead z (some v)) =
          fun _ => 0 := by
        funext z
        simp only [logChoiceOrd, ite_eq_right hv]
      rw [heq]
      exact analyticAt_const

/-- Expand `boundedPrefactorOrd`. Ordinary target inclusion gives analytic
clock corrections and backgrounds. For `logChoiceOrd`, `none` is one and
`some l` is zero or a constant times an exponential of a background.
Multiply the exponential factors and the finite product, following the
analytic-factor construction in `contDiffOn_boundedPrefactorOrd_shift`.
Source: `06-additive.tex:1211–1252,1385–1450`. -/
theorem analyticOnNhd_boundedPrefactorOrd (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (n' : ℕ) (bpow : ℤ) {fpow : ℕ} (δ : Fin fpow → Option (Fin m)) :
    AnalyticOnNhd ℂ (boundedPrefactorOrd hmodel X G n' bpow δ)
      (additiveGeomOrdDomain X G) := by
  let E := additiveChartExtension G
  intro w hw
  have htarget := additiveGeomOrdDomain_subset_target X G hw
  have hE : w ∈ E.domain := htarget.1.1.1.1.1
  have hc0 : w ∈ (additiveChartData G).clock0.domain := htarget.1.1.1.1.2
  have hc1 : w ∈ (additiveChartData G).clock1.domain := htarget.1.1.1.2
  have h1 : AnalyticAt ℂ
      (fun z => Complex.exp (-(n' : ℂ) * (chartClock1Ord G z - chartClock0Ord G z))) w :=
    (analyticAt_const.mul ((analyticAt_chartClock1Ord G hc1).sub
      (analyticAt_chartClock0Ord G hc0))).cexp
  have h2 : AnalyticAt ℂ
      (fun z => Complex.exp (((bpow : ℂ) / (X.denominator : ℂ)) *
        ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
          E.background z (additiveOuterLeadNode hmodel G)))) w :=
    (analyticAt_const.mul (analyticAt_const.add
      (E.background_analytic (additiveOuterLeadNode hmodel G) w hE))).cexp
  have hp : AnalyticAt ℂ
      (fun z => ∏ t : Fin fpow, logChoiceOrd E (additiveOuterLeadNode hmodel G) z (δ t)) w :=
    Finset.analyticAt_fun_prod _ fun t _ =>
      analyticAt_logChoiceOrd_of_domain E _ (δ t) hE
  exact (h1.mul h2).mul hp

end Hilbert16.AdditiveA
