import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Analyticity of the ordinary large prefactors -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Expand `largePrefactorOrd`. The clock corrections and backgrounds are
analytic on `additiveGeomOrdDomain`, by its inclusion in the ordinary
target. Their exponential factors are analytic. For each `logChoiceOrd`,
split the option: `none` is one; `some l` is zero or a constant times the
exponential of the background. Multiply the finitely many factors, as
in the analytic-factor construction in `contDiffOn_largePrefactorOrd_shift`.
Source: `06-additive.tex:1211–1252,1436–1450`. -/
theorem analyticOnNhd_largePrefactorOrd (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r₀ : Fin G.primaryCount) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m)) :
    AnalyticOnNhd ℂ (largePrefactorOrd hmodel X G r₀ n' π γ δ)
      (additiveGeomOrdDomain X G) := by
  intro w hw
  let E := additiveChartExtension G
  have htarget := additiveGeomOrdDomain_subset_target X G hw
  have hE : w ∈ E.domain := htarget.1.1.1.1.1
  have hc0 : w ∈ (additiveChartData G).clock0.domain := htarget.1.1.1.1.2
  have hc1 : w ∈ (additiveChartData G).clock1.domain := htarget.1.1.1.2
  have hbg (u : Fin m) : AnalyticAt ℂ (fun z => E.background z u) w :=
    E.background_analytic u w hE
  have h1 : AnalyticAt ℂ
      (fun z => Complex.exp (-(n' : ℂ) *
        (chartClock1Ord G z - chartClock0Ord G z))) w :=
    (analyticAt_const.mul ((analyticAt_chartClock1Ord G hc1).sub
      (analyticAt_chartClock0Ord G hc0))).cexp
  have h2 : AnalyticAt ℂ
      (fun z => Complex.exp (((π.1 : ℂ) / (X.denominator : ℂ)) *
        ((Real.log ((G.primary r₀).coefficient (primaryLead (G.primary r₀))) : ℂ) +
          E.background z (primaryLead (G.primary r₀))))) w :=
    (analyticAt_const.mul (analyticAt_const.add (hbg _))).cexp
  have h3 : AnalyticAt ℂ
      (fun z => Complex.exp (((π.2.1 : ℂ) / (X.denominator : ℂ)) *
        ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
          E.background z (additiveOuterLeadNode hmodel G)))) w :=
    (analyticAt_const.mul (analyticAt_const.add (hbg _))).cexp
  have hchoice (uLead : Fin m) (o : Option (Fin m)) :
      AnalyticAt ℂ (fun z => logChoiceOrd E uLead z o) w := by
    cases o with
    | none => exact analyticAt_const
    | some v =>
        by_cases hv : F.coefficient uLead v ≠ 0
        · have heq :
              (fun z : ComplexSpace n => logChoiceOrd E uLead z (some v)) =
              fun z => (F.coefficient uLead v : ℂ) * Complex.exp (E.background z v) := by
            funext z
            unfold logChoiceOrd
            exact ite_eq_left hv
          rw [heq]
          exact analyticAt_const.mul ((hbg v).cexp)
        · have heq :
              (fun z : ComplexSpace n => logChoiceOrd E uLead z (some v)) =
              fun _ => 0 := by
            funext z
            unfold logChoiceOrd
            exact ite_eq_right hv
          rw [heq]
          exact analyticAt_const
  have hp1 : AnalyticAt ℂ
      (fun z => ∏ t : Fin π.2.2.1, logChoiceOrd E (primaryLead (G.primary r₀)) z (γ t)) w :=
    Finset.analyticAt_fun_prod _ fun t _ => hchoice _ (γ t)
  have hp2 : AnalyticAt ℂ
      (fun z => ∏ t : Fin π.2.2.2, logChoiceOrd E (additiveOuterLeadNode hmodel G) z (δ t)) w :=
    Finset.analyticAt_fun_prod _ fun t _ => hchoice _ (δ t)
  exact (((h1.mul h2).mul h3).mul hp1).mul hp2

end Hilbert16.AdditiveA
