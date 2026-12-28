import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
/-! # Openness of the ratio margin of the finite-anchor bands -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The first component of the evaluation point at band `j` is analytic at every point whose
ordinary part lies in the ordinary domain of the presentation. -/
private theorem analyticAt_pointAt_fst {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) {x : ComplexSpace (n + k)} (hord : complexOrdinaryPart x ∈ P.ordinaryDomain) :
    AnalyticAt ℂ (fun z => (P.pointAt j z).1) x := by
  classical
  have hE : complexOrdinaryPart x ∈ E.domain := P.ordinaryDomain_chart hord
  apply analyticAt_pi_iff.mpr
  intro t
  change AnalyticAt ℂ (fun z => if P.Early j t then (0 : ℂ) else P.argument t z) x
  split_ifs
  · exact analyticAt_const
  · exact (analyticAt_flagShiftFrom_local E 0 (P.exponent t) hE).mul
      (analyticAt_comp_local (P.factor_analytic t _ hord) (analyticAt_complexOrdinaryPart_local x))

/- Proof sketch. On `P.extractDomain j` (`P := additiveGeomPresentation hmodel X G`, open by
`P.isOpen_extractDomain j`) the three functions `x ↦ ‖chartClock0Val G x‖`,
`x ↦ Real.exp (outerLeadLog hmodel G x).re` and `x ↦ ‖additiveSmallArgs … (P.pointAt j x) 0‖ ^ d`
are continuous: `analyticAt_chartClock0Val` and `analyticAt_nodeScaleLog` as in
`isOpen_additivePrefixDomain` (`PrefixShifts.lean`, the sets `InnerSet`, `CmpSet`); for the third,
`x ↦ P.pointAt j x` is analytic at `x` as `hpt1` in `analyticAt_paramExtract` (`PrefixShiftsBase.lean`),
`P.pointAt j x ∈ P.room = additiveGeomRoom` (`‖Θ_Q‖, ‖Θ_q‖ < 1/16`, ordinary part in
`additiveGeomOrdDomain`), so `analyticAt_additiveSmallArgs` applies at `P.pointAt j x`. Then the set is
`P.extractDomain j ∩ f ⁻¹' Ioi 0` with `f x = 16 ‖q x‖ - ‖ζ₀‖^d e^{Re L}`
(`ContinuousOn.isOpen_inter_preimage`). Source: `06-additive.tex:1211–1252`. -/
/-- The ratio margin is an open condition on the extraction domain of the band.
Source: `06-additive.tex:1077–1078,1211–1252`. -/
theorem isOpen_extractDomain_inter_ratioMargin (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (j : ℕ) :
    IsOpen ((additiveGeomPresentation hmodel X G).extractDomain j ∩
      {x | additiveRatioMargin hmodel X G j x}) := by
  have hP : IsOpen ((additiveGeomPresentation hmodel X G).extractDomain j) :=
    (additiveGeomPresentation hmodel X G).isOpen_extractDomain j
  have hsubY : (additiveGeomPresentation hmodel X G).extractDomain j ⊆
      complexOrdinaryPart ⁻¹' (additiveChartData G).ordinaryDomain :=
    fun x hx => (additiveGeomOrdDomain_subset_target X G hx.1).1.1
  have hexpA : ∀ x ∈ (additiveGeomPresentation hmodel X G).extractDomain j,
      ContinuousAt (fun z => Real.exp (outerLeadLog hmodel G z).re) x := by
    intro x hx
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain := (hsubY hx).1.1.1
    have han : AnalyticAt ℂ (outerLeadLog hmodel G) x :=
      analyticAt_const.add (analyticAt_nodeScaleLog (additiveChartExtension G) _ hE)
    exact Real.continuous_exp.continuousAt.comp
      (Complex.continuous_re.continuousAt.comp han.continuousAt)
  have hqA : ∀ x ∈ (additiveGeomPresentation hmodel X G).extractDomain j,
      ContinuousAt (fun z => ‖chartClock0Val G z‖) x := fun x hx =>
    continuous_norm.continuousAt.comp (analyticAt_chartClock0Val G (hsubY hx)).continuousAt
  have hζA : ∀ x ∈ (additiveGeomPresentation hmodel X G).extractDomain j,
      ContinuousAt (fun z => ‖additiveSmallArgs hmodel X G
        ((additiveGeomPresentation hmodel X G).pointAt j z) 0‖) x := by
    intro x hx
    have hord : complexOrdinaryPart x ∈ (additiveGeomPresentation hmodel X G).ordinaryDomain :=
      hx.1
    have hroom : (additiveGeomPresentation hmodel X G).pointAt j x ∈
        (additiveGeomPresentation hmodel X G).room := hx.2
    have hy : ((additiveGeomPresentation hmodel X G).pointAt j x).2 ∈
        additiveGeomOrdDomain X G := hroom.1
    have hθQ : ‖additiveThetaQ hmodel G ((additiveGeomPresentation hmodel X G).pointAt j x)‖
        < 1 / 2 := by
      have := hroom.2.1
      linarith
    have hθq : ‖additiveThetaInner G ((additiveGeomPresentation hmodel X G).pointAt j x)‖
        < 1 / 2 := by
      have := hroom.2.2.1
      linarith
    have hargs : AnalyticAt ℂ (additiveSmallArgs hmodel X G)
        ((additiveGeomPresentation hmodel X G).pointAt j x) :=
      analyticAt_additiveSmallArgs hmodel X G hy hθQ hθq
    have hpt : AnalyticAt ℂ (fun z => (additiveGeomPresentation hmodel X G).pointAt j z) x :=
      (analyticAt_pointAt_fst (additiveGeomPresentation hmodel X G) j hord).prod
        (analyticAt_complexOrdinaryPart_local x)
    have hcomp : AnalyticAt ℂ (fun z => additiveSmallArgs hmodel X G
        ((additiveGeomPresentation hmodel X G).pointAt j z)) x :=
      analyticAt_comp_of hpt hargs
    exact continuous_norm.continuousAt.comp
      ((continuous_apply (0 : Fin 5)).continuousAt.comp hcomp.continuousAt)
  have hf : ContinuousOn (fun x => 16 * ‖chartClock0Val G x‖ -
      ‖additiveSmallArgs hmodel X G ((additiveGeomPresentation hmodel X G).pointAt j x) 0‖ ^
        X.denominator * Real.exp (outerLeadLog hmodel G x).re)
      ((additiveGeomPresentation hmodel X G).extractDomain j) := by
    intro x hx
    have h16 : ContinuousAt (fun _ : ComplexSpace (n + k) => (16 : ℝ)) x := continuousAt_const
    have h1 : ContinuousAt (fun z => 16 * ‖chartClock0Val G z‖) x := h16.mul (hqA x hx)
    have h2 : ContinuousAt (fun z => ‖additiveSmallArgs hmodel X G
        ((additiveGeomPresentation hmodel X G).pointAt j z) 0‖ ^ X.denominator *
          Real.exp (outerLeadLog hmodel G z).re) x :=
      ContinuousAt.mul ((hζA x hx).pow X.denominator) (hexpA x hx)
    exact (h1.sub h2).continuousWithinAt
  have hset : (additiveGeomPresentation hmodel X G).extractDomain j ∩
      {x | additiveRatioMargin hmodel X G j x} =
      (additiveGeomPresentation hmodel X G).extractDomain j ∩
        (fun x => 16 * ‖chartClock0Val G x‖ -
          ‖additiveSmallArgs hmodel X G ((additiveGeomPresentation hmodel X G).pointAt j x) 0‖ ^
            X.denominator * Real.exp (outerLeadLog hmodel G x).re) ⁻¹' Ioi 0 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi,
      additiveRatioMargin, sub_pos]
  rw [hset]
  exact hf.isOpen_inter_preimage hP isOpen_Ioi

end Hilbert16.AdditiveA
