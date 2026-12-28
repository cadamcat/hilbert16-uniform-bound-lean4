import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.EndpointIntegrals.EndpointIdentities
import Hilbert16.TerminalAnnuli.GenericSubarc
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogArgsAnalytic
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLetter
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.LogSubarc
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
import Hilbert16.TerminalAnnuli.TransverseRegular
/-!
# Right-endpoint regularity of logarithmic letter mismatches

As a function of the proposed right endpoint, the logarithmic letter mismatch
is the right chart state minus a function of the right chart clock, so its
derivative is nonzero on a chart direction keeping the clock fixed.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.EndpointIntegrals Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable {nL nR : ℕ}

theorem log_right_regular (C : LogChartAtlas P) (i j : Fin C.count) {ε : ℝ}
    (N : AnnulusForm P ε) (D : LogSpecData nL nR N.profiles.count N.factor.ordinaryCount)
    (M : MixedRoom D.spec) (V : PolynomialVectorField) (hV : V.DegreeLE d) (eL z₀ : Plane)
    (hz₀ : Fin.append (A.parameter V) (planeCoordinates z₀) ∈ P.region)
    (hbase : Fin.append (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair eL z₀) ∈ logBase i j D M) :
    fderiv ℝ (fun z => logMismatch C i j D M (Fin.append (logLetterParam C N.factor.ordinary
      (signedAmp C N) (annulusChi N) V) (endpointPair eL z))) z₀ ≠ 0 := by
  set p := A.parameter V with hp
  have hφeq : (fun z => logMismatch C i j D M (Fin.append (logLetterParam C N.factor.ordinary
      (signedAmp C N) (annulusChi N) V) (endpointPair eL z))) =
      fun z => rState C j V z - flowSide C i N D M V eL (rClock C j V z) := by
    funext z
    exact logMismatch_right C i j N D M V eL z
  rw [hφeq]
  set U : Set Plane := {z | Fin.append p (planeCoordinates z) ∈ P.region} with hU
  have hUopen : IsOpen U := P.region_fiber_open p
  have hrdom : Fin.append (C.param V) (planeCoordinates z₀) ∈ C.domain j := by
    have h1 := hbase.1.2
    rwa [rightPt_letter, rightEndpoint_endpointPair] at h1
  set g : Plane → Plane := fun z => P.coordinate (Fin.append p (planeCoordinates z)) with hg
  have hgan : AnalyticAt ℝ g z₀ := P.coordinate_analytic p z₀ hz₀
  have hgd := hgan.differentiableAt.hasFDerivAt
  have hτpos : 0 < (g z₀).1 := P.positive_clock _ hz₀
  have hupos : 0 < (g z₀).2 := N.positive_state _ hz₀
  obtain ⟨hlogτ, hlogu⟩ := log_chart_hasFDerivAt hgd hτpos hupos
  have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧
      Fin.append (C.param V) (planeCoordinates z) ∈ C.domain j := by
    have hpc : Continuous (fun z : Plane => Fin.append (C.param V) (planeCoordinates z)) := by
      refine continuous_iff_continuousAt.mpr fun z => ?_
      refine (append_analytic' (f := fun _ : Plane => C.param V) analyticAt_const ?_).continuousAt
      refine AnalyticAt.pi fun idx => ?_
      fin_cases idx
      · exact analyticAt_fst
      · exact analyticAt_snd
    exact Filter.Eventually.and (show ∀ᶠ z in 𝓝 z₀, z ∈ U from hUopen.mem_nhds hz₀)
      (show ∀ᶠ z in 𝓝 z₀, Fin.append (C.param V) (planeCoordinates z) ∈ C.domain j from
        hpc.continuousAt.preimage_mem_nhds ((C.domain_open j).mem_nhds hrdom))
  set dΘ := (C.sign : ℝ) • (((g z₀).1)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ g z₀))
    with hdΘ
  set dΥ := ((g z₀).2)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ g z₀) with hdΥ
  have hΘ : HasFDerivAt (rClock C j V) dΘ z₀ := by
    apply (hlogτ.const_mul (C.sign : ℝ)).congr_of_eventuallyEq
    filter_upwards [hnear] with z hz
    exact (C.identity V hV j z hz.1 hz.2).1
  have hΥ : HasFDerivAt (rState C j V) dΥ z₀ := by
    apply hlogu.congr_of_eventuallyEq
    filter_upwards [hnear] with z hz
    exact (C.identity V hV j z hz.1 hz.2).2
  have hargs_dom : argsAt C i N D V eL (rClock C j V z₀) ∈ M.domain := by
    have h3 := logArgs_right C i j N D V eL z₀
    rw [← h3]
    exact hbase.2
  have hflow_d : DifferentiableAt ℝ (flowSide C i N D M V eL) (rClock C j V z₀) := by
    have htr := (M.transfer_analytic _ hargs_dom).comp (argsAt_analytic C i N D V eL _)
    exact ((analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub
      analyticAt_const))).add htr).differentiableAt
  have hφd : HasFDerivAt (fun z => rState C j V z - flowSide C i N D M V eL (rClock C j V z))
      (dΥ - deriv (flowSide C i N D M V eL) (rClock C j V z₀) • dΘ) z₀ :=
    hΥ.sub (hflow_d.hasDerivAt.comp_hasFDerivAt z₀ hΘ)
  rw [hφd.fderiv]
  obtain ⟨w, hw0⟩ := (P.chart_regular p z₀ hz₀).2 ((0 : ℝ), (1 : ℝ))
  have hw : (fderiv ℝ g z₀) w = ((0 : ℝ), (1 : ℝ)) := hw0
  intro h0
  have hval := congrArg (fun L : Plane →L[ℝ] ℝ => L w) h0
  have hΘw : dΘ w = 0 := by simp [hdΘ, hw]
  have hΥw : dΥ w = ((g z₀).2)⁻¹ := by simp [hdΥ, hw]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, hΘw, hΥw, smul_zero,
    sub_zero, ContinuousLinearMap.zero_apply] at hval
  exact inv_ne_zero hupos.ne' hval

#print axioms log_right_regular

end Hilbert16.TerminalAnnuli
