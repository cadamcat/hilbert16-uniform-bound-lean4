import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Feedback at the independent transverse argument -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.Retest Hilbert16.FlagSequences ContinuousLinearMap

namespace ScheduledRatio

variable {ν : FlagExponent D.m} {r : Space D.n → ℝ}

def amplitude (D : ScheduledPreparedEndpoint source) (ν : FlagExponent D.m) (r : Space D.n → ℝ)
    (x : Space (D.n+D.k)) : ℝ := r (packetOrdinaryInput x) * D.field.monomial ν x

theorem promotion_amplitude (D : ScheduledPreparedEndpoint source)
    (ν : FlagExponent D.m) (sign c : ℝ) (u : Space D.n) :
    amplitude D ν (fun t => sign * Real.exp (-(c + ∑ j, u j * t j))) =
      fun x => sign * D.affineWidth ν c u x := by
  funext x
  unfold amplitude ScheduledPreparedEndpoint.affineWidth
  ring

theorem amplitude_analytic (form : ScheduledRatio r) :
    AnalyticOnNhd ℝ (amplitude D ν r) D.field.core.realDomain := by
  cases form with
  | thickness c j =>
    have mono := D.affineWidth_analytic ν 0 0
    rw [ScheduledPreparedEndpoint.affineWidth_zero] at mono
    intro x hx
    exact (analyticAt_const.add
      ((ContinuousLinearMap.proj (Fin.castAdd D.k j) : Space (D.n+D.k) →L[ℝ] ℝ).analyticAt x)).mul
      (mono x hx)
  | promotion sign c u =>
    rw [promotion_amplitude]
    exact fun x hx => analyticAt_const.mul (D.affineWidth_analytic ν c u x hx)

/-- The derivative of the complete right hand side tends to
zero on independent neighborhoods before solving the transverse
equation. This bound includes the explicit ordinary factor.
Source: `05-elimination.tex:120–175,345–378`. -/
theorem amplitude_decay (form : ScheduledRatio r)
    (formation : ScheduledPreparedFormationOn source) (uncut : D.NoCut) (positive : 0 < ν) :
    Tendsto (fun x => fderiv ℝ (amplitude D ν r) x) D.sourceFilter (𝓝 0) := by
  cases form with
  | thickness c j =>
    let L : Space (D.n+D.k) →L[ℝ] ℝ := .proj (Fin.castAdd D.k j)
    obtain ⟨small, derivative⟩ := uncut.monomial_decay formation positive
    have unit : Tendsto (fun x => c + L x) D.sourceFilter (𝓝 (c + D.b j)) :=
      tendsto_const_nhds.add (tendsto_pi_nhds.mp D.source_ordinary j)
    have limit := (unit.smul derivative).add (small.smul (tendsto_const_nhds (x := L)))
    rw [smul_zero, zero_smul, add_zero] at limit
    have mono := D.affineWidth_analytic ν 0 0
    rw [ScheduledPreparedEndpoint.affineWidth_zero] at mono
    refine limit.congr' ?_
    filter_upwards [uncut.source_inside] with x hx
    exact (((L.hasFDerivAt.const_add c).mul (mono x hx).differentiableAt.hasFDerivAt).fderiv).symm
  | promotion sign c u =>
    rw [promotion_amplitude]
    have small : Tendsto (fun x => fderiv ℝ (D.affineWidth ν c u) x) D.sourceFilter (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_zero, norm_iteratedFDeriv_one] using (D.affineWidth_jet ν c u uncut formation positive 1).norm
    have limit := (tendsto_const_nhds (x := sign)).smul small
    rw [smul_zero] at limit
    refine limit.congr' ?_
    filter_upwards [uncut.source_inside] with x hx
    exact (((D.affineWidth_analytic ν c u x hx).differentiableAt.hasFDerivAt.const_mul sign).fderiv).symm

#print axioms promotion_amplitude
#print axioms amplitude_analytic
#print axioms amplitude_decay

end ScheduledRatio


end Hilbert16.CleanRoom.Route
