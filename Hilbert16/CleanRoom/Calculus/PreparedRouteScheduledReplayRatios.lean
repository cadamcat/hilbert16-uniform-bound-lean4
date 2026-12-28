import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The independent Taylor argument for both calibrated substitutions -/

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

/-- The passive parameter of the fitted thickness is the first
ordinary argument of the retested chart. Its value is kept while
the transverse argument is made independent.
Source: `05-elimination.tex:233–245,345–352,387–400,750–767`. -/
theorem ScheduledThicknessOpening.prepare (U : ScheduledThicknessOpening D w ν c)
    (laws : ScheduledPreparedRouteLaws source) (current : ScheduledCurrentRetest U.retest.result)
    (uncut : D.NoCut) (transverse : ScheduledTransverse D w) (positive : 0 < ν) :
    Nonempty (ScheduledCalibratedInput U.retest.result (U.retest.paired.slot w)
      (raiseExponent U.retest.paired.node ν) (fun x => c + x U.axis)) := by
  have pos := raiseExponent_strictMono U.retest.paired.node positive
  change raiseExponentAdd U.retest.paired.node 0 < _ at pos
  rw [map_zero] at pos
  have old := transverse.retained U.retest.paired U.retest.history.2.1 (U.retest.history.1.arrays w).limits
  refine current.calibrate_input laws (U.retest.history.noCut uncut) _ old pos
    (.thickness c U.axis) ?_ ?_
  · intro x y agree
    have size := U.size
    have first := U.first
    obtain ⟨_, _, i, _⟩ := transverse
    have := i.isLt
    exact congrArg (c + ·) (agree U.axis (by omega))
  · intro a
    unfold scheduledSamples
    rw [U.samples.scalar, U.calibration a, (U.samples.read a).monomial, U.samples.hit]
    have h : 0 < D.field.monomial ν (D.anchors.point (U.retest.selected a)) := Real.exp_pos _
    exact (div_mul_cancel₀ _ h.ne').symm

namespace ScheduledPromotionReplay

variable {l : ℕ} {O : OrdinaryFlag D.F l} {values : ℕ → ℝ}
  {R : ScheduledPromotionReplay D O values} (U : R.Calibrated)

def Calibrated.factor (x : Space R.result.n) : ℝ :=
  lateralSign R.sign * Real.exp (-(R.constant + ∑ j, U.weights j * x j))

theorem Calibrated.independent (transverse : ScheduledTransverse D w) (x y : Space R.result.n)
    (agree : ∀ i : Fin R.result.n, i.val + 1 < R.result.n → x i = y i) :
    U.factor x = U.factor y := by
  have eq : ∑ j, U.weights j * x j = ∑ j, U.weights j * y j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases earlier : j.val + 1 < R.result.n
    · rw [agree j earlier]
    obtain ⟨_, _, i, last, _⟩ := transverse
    have shift := R.history.2.1.1 i
    have le : D.n ≤ R.result.n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding R.paired.ordinary
    have same : j = R.paired.ordinary i := Fin.ext (by omega)
    rw [same, U.zero, zero_mul, zero_mul]
  unfold factor
  rw [eq]

/-- The calibrated promotion is an ordinary exponential factor
times a strict current monomial. The ordinary factor is independent
of the displaced last argument, also for a free residual.
Source: `05-elimination.tex:103–135,233–245,354–378,387–400`. -/
theorem Calibrated.prepare (laws : ScheduledPreparedRouteLaws source)
    (current : ScheduledCurrentRetest R.result) (uncut : D.NoCut)
    (transverse : ScheduledTransverse D w) (old : ∀ a, (D.slots w).value (D.anchors.point a) = values a) :
    Nonempty (ScheduledCalibratedInput R.result (R.paired.slot w) R.actualExponent U.factor) := by
  refine current.calibrate_input laws (R.history.noCut uncut) _ (R.transverse w transverse)
    R.actualExponent_positive (.promotion (lateralSign R.sign) R.constant U.weights)
    (U.independent transverse) ?_
  intro a
  unfold scheduledSamples
  rw [U.slot w old, factor]
  ring

#print axioms Calibrated.independent
#print axioms Calibrated.prepare

end ScheduledPromotionReplay

#print axioms ScheduledThicknessOpening.prepare

end Hilbert16.CleanRoom.Route
