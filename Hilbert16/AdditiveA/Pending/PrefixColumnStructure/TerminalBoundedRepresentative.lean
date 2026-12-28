import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.OrdinaryRepresentatives
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Common-room representatives of bounded terminal coefficient germs -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Expand `boundedGerm` and `AdditiveChargeData.terminal`. Off the listed
prefactors use zero. Otherwise compose `X.boundedFormal` with the pair
`(chartClock0Ord G, chartBoundedOrd G)`. Its first coordinate is in the
inner room by `ordinary_clock0_mem_innerRoom_on_geomOrd`, and its second
is in `X.room` by ordinary target inclusion. Apply `boundedFormal_analytic`
to this analytic pair. Real agreement of the clock and bounded extensions
gives the germ equality. Unfold `ordinaryGermAt` using
`additiveCharge_bounded_analytic` at `D.ordinary_contains`.
Source: `06-additive.tex:1385–1402,1713–1748`. -/
theorem terminalBoundedGerm_representedOn (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hv : G.clockExpression 0 = .ordinary v) (word : List (Fin a)) (sign : Bool)
    (p : ℕ × (ℤ × ℕ) × (Fin 2 → ℕ)) :
    OrdinaryRepresentedOn (additiveGeomOrdDomain X G)
      (X.terminal.boundedGerm G v word sign p) := by
  classical
  let g : Space n → ℂ := fun t =>
    X.terminal.bounded word sign p.1 p.2.1 p.2.2 (v.value t) (G.boundedArguments t)
  have hg : AnalyticAt ℝ g b :=
    additiveCharge_bounded_analytic X G hv word sign p.1 p.2.1 p.2.2 D.ordinary_contains
  by_cases hcond : p.2.1 ∈ X.boundedPrefactors word sign p.1
  · refine ⟨fun w =>
      X.boundedFormal word sign p.1 p.2.1 p.2.2 (chartClock0Ord G w) (chartBoundedOrd G w), ?_, ?_⟩
    · intro w hw
      have htarget := additiveGeomOrdDomain_subset_target X G hw
      have hc0 : w ∈ (additiveChartData G).clock0.domain := htarget.1.1.1.1.2
      have hroom : chartBoundedOrd G w ∈ X.room := htarget.1.2
      obtain ⟨hq_in, _⟩ := ordinary_clock0_mem_innerRoom_on_geomOrd X G hv sign hw
      have hpair : AnalyticAt ℂ (fun z => (chartClock0Ord G z, chartBoundedOrd G z)) w :=
        (analyticAt_chartClock0Ord G hc0).prod
          (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
      exact analyticAt_comp_of hpair
        (X.boundedFormal_analytic word sign p.1 p.2.1 p.2.2
          (chartClock0Ord G w, chartBoundedOrd G w) ⟨hq_in, hroom⟩)
    · unfold AdditiveATerminalData.boundedGerm ordinaryGermAt
      rw [dite_eq_left hg]
      apply Germ.coe_eq.mpr
      filter_upwards [Metric.ball_mem_nhds b (additiveChartExtension G).radius_positive] with t ht
      have hclk : chartClock0Ord G (complexify t) = (v.value t : ℂ) := by
        have hagree := chartClock0Ord_real_agreement G t ht
        rw [hv] at hagree
        simpa [clockOrdinaryPart_local] using hagree
      have hbnd : chartBoundedOrd G (complexify t) = complexify (G.boundedArguments t) := by
        funext j
        simpa [chartBoundedOrd, AdditiveChartData.boundedOrd, complexify] using
          ((additiveChartData G).bounded j).real_agreement t ht
      unfold AdditiveChargeData.terminal
      dsimp only
      rw [ite_eq_left hcond, hclk, hbnd]
  · refine ⟨fun _ => (0 : ℂ), fun _ _ => analyticAt_const, ?_⟩
    unfold AdditiveATerminalData.boundedGerm ordinaryGermAt
    rw [dite_eq_left hg]
    apply Germ.coe_eq.mpr
    refine Filter.Eventually.of_forall fun t => ?_
    unfold AdditiveChargeData.terminal
    dsimp only
    rw [ite_eq_right hcond]

end Hilbert16.AdditiveA
