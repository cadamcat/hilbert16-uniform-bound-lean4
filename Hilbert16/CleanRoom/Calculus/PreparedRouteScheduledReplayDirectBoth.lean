import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDirect
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFresh
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayParameter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayRatios
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledResidualDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Direct derivative bounds on the independent Taylor chart -/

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

open Hilbert16.EliminationCharts Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.OneRateLayers

variable {w : Fin (D.d+1)} {ν : FlagExponent D.m} {c : ℝ}

private theorem fresh_before_last (p : ScheduledPreparedRetention D E) (pass : p.Passive)
    (transverse : ScheduledTransverse D w) {ξ : Fin (E.n+E.k)} (fresh : ξ ∉ range p.position)
    (i : Fin E.n) (last : i.val + 1 = E.n) : Fin.castAdd E.k i ≠ ξ := by
  obtain ⟨_, _, z, hz, _⟩ := transverse
  have shift := pass.1 z
  have le : D.n ≤ E.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  have eq : p.ordinary z = i := Fin.ext (by omega)
  intro h
  exact fresh ⟨Fin.castAdd D.k z, by simp only [ScheduledPreparedRetention.position, Fin.addCases_left, eq, h]⟩

namespace ScheduledThicknessOpening

variable (U : ScheduledThicknessOpening D w ν c)
  (J : ScheduledCalibratedInput U.retest.result (U.retest.paired.slot w)
    (raiseExponent U.retest.paired.node ν) (fun x => c + x U.axis))

theorem direct (uncut : D.NoCut) (transverse : ScheduledTransverse D w) :
    ∀ᶠ x in J.result.sourceFilter, 1 * J.result.field.monomial J.width x ≤
      |fderiv ℝ (ScheduledRatio.amplitude J.result J.width J.ratio) x
        (J.direction (Fin.castAdd U.retest.result.k U.axis))| := by
  have good := U.retest.history.noCut uncut
  have old := transverse.retained U.retest.paired U.retest.history.2.1 (U.retest.history.1.arrays w).limits
  refine J.direct_lower good old (.thickness c U.axis) ?_ _
    (fresh_before_last _ U.retest.history.2.1 transverse U.fresh_direction)
    (U.retest.paired.fresh_slot U.retest.history.1 uncut good U.fresh_direction w) ?_
  · intro x y agree
    have size := U.size
    have first := U.first
    obtain ⟨_, _, i, _⟩ := transverse
    have := i.isLt
    exact congrArg (c + ·) (agree U.axis (by omega))
  · filter_upwards [U.parameter_derivative uncut] with x hx
    rw [one_mul, hx]
    exact le_abs_self _

#print axioms direct

end ScheduledThicknessOpening

namespace ScheduledPromotionReplay

variable {l : ℕ} {O : OrdinaryFlag D.F l} {values : ℕ → ℝ}
  {R : ScheduledPromotionReplay D O values} (U : R.Calibrated) {ξ : Fin (R.result.n+R.result.k)}
  (J : ScheduledCalibratedInput R.result (R.paired.slot w) R.actualExponent U.factor)

theorem Calibrated.direct (h : R.Replacement ξ) (uncut : D.NoCut) (transverse : ScheduledTransverse D w)
    (prior : ScheduledRebasedStart R.extension R.result) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in J.result.sourceFilter, c * J.result.field.monomial J.width x ≤
      |fderiv ℝ (ScheduledRatio.amplitude J.result J.width J.ratio) x (J.direction ξ)| := by
  have good := R.history.noCut uncut
  obtain ⟨b, pos, direct⟩ := U.parameter_derivative h uncut prior
  exact ⟨b, pos, J.direct_lower good (R.transverse w transverse)
    (.promotion (lateralSign R.sign) R.constant U.weights) (U.independent transverse) ξ
    (fresh_before_last _ R.history.2.1 transverse h.fresh)
    (R.paired.fresh_slot R.history.1 uncut good h.fresh w) direct⟩

#print axioms Calibrated.direct

end ScheduledPromotionReplay

end Hilbert16.CleanRoom.Route
