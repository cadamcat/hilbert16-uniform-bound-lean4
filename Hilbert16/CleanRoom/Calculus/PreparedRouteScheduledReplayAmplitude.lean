import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseDifferential
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseModerate
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The direct derivative through the transverse change of variables -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledCalibratedInput

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.OneRateLayers

variable {w : Fin (D.d+1)} {ν : FlagExponent D.m} {r : Space D.n → ℝ}
  (U : ScheduledCalibratedInput D w ν r)

def width := raiseExponent U.openInput.node ν

def ratio (x : Space U.result.n) := r (x ∘ U.openInput.indexEquiv)

theorem amplitude_germ
    (independent : ∀ x y, (∀ i : Fin D.n, i.val + 1 < D.n → x i = y i) → r x = r y) :
    ∀ᶠ x in U.result.sourceFilter,
      ScheduledRatio.amplitude U.result U.width U.ratio =ᶠ[𝓝 x]
        ScheduledRatio.amplitude D ν r ∘ U.openInput.input := by
  let X := U.openInput
  filter_upwards [X.uncut.source_inside, X.reads] with x hx h
  filter_upwards [U.result.field.core.realDomain_open.mem_nhds hx, h] with y hy test
  unfold ScheduledRatio.amplitude
  rw [Function.comp_apply]
  apply congrArg₂ (· * ·)
  · apply independent
    intro i hi
    exact (X.ordinary _ hy i (X.indexEquiv i) hi ((X.index_same i).trans (Nat.zero_add _).symm)).symm
  · simp only [width, RealPacketField.monomial, raiseExponent,
      exponentCoordinates_ofCoordinates, extendScaleCoefficient_sum]
    exact congrArg (fun t : ℝ => Real.exp (-t)) (Finset.sum_congr rfl fun j _ =>
      congrArg (exponentCoordinates D.m ν j * ·) (test.2.1 j))

/-- The derivative holding the transverse argument fixed is
computed on the chart before the ordinary change. This keeps
the direct residual distinct from variations of earlier records.
Source: `05-elimination.tex:333–378`. -/
theorem direct (uncut : D.NoCut) (regular : ScheduledTransverse D w) (form : ScheduledRatio r)
    (independent : ∀ x y, (∀ i : Fin D.n, i.val + 1 < D.n → x i = y i) → r x = r y) :
    ∀ᶠ x in U.result.sourceFilter, ∀ (v : Space (U.result.n+U.result.k)) d,
      fderiv ℝ (D.slots w).value (U.openInput.input x) d = v (Fin.castAdd U.result.k U.openInput.axis) →
      (∀ i : Fin D.n, i.val + 1 < D.n →
        d (Fin.castAdd D.k i) = v (Fin.castAdd U.result.k (U.openInput.indexEquiv i))) →
      (∀ i, d (Fin.natAdd D.n i) = v (Fin.natAdd U.result.n (U.openInput.free i))) →
      fderiv ℝ (ScheduledRatio.amplitude U.result U.width U.ratio) x v =
        fderiv ℝ (ScheduledRatio.amplitude D ν r) (U.openInput.input x) d := by
  let X := U.openInput
  have inside := (X.maps.tendsto_source X.strict).eventually uncut.source_inside
  filter_upwards [U.amplitude_germ independent, X.fixed_direction uncut regular,
    X.smooth, inside] with x eq active smooth on v d same ordinary free
  have derivative := (form.amplitude_analytic (D := D) (ν := ν) _ on).differentiableAt
  have read : fderiv ℝ X.input x v = d := by
    refine active v d same ?_ free
    intro i j hi hj
    have e : j = X.indexEquiv i := Fin.ext (hj.trans ((Nat.zero_add _).trans (X.index_same _).symm))
    subst j
    exact ordinary i hi
  rw [eq.fderiv_eq, fderiv_comp _ derivative smooth.differentiableAt, ContinuousLinearMap.comp_apply, read]

#print axioms amplitude_germ
#print axioms direct

end Hilbert16.CleanRoom.Route.ScheduledCalibratedInput
