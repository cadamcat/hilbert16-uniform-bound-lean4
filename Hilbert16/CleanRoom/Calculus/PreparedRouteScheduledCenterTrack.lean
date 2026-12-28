import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibrationPosition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Tracking an earlier center through the completed replay -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift

namespace Mark

variable {D : ScheduledPreparedEndpoint source} (M : Mark V D)

theorem calibrated {w : Fin (D.d+1)} {ν : FlagExponent D.m} {r : Space D.n → ℝ}
    (J : ScheduledCalibratedInput D w ν r) (old : D.NoCut) :
    ∃ Q : Mark V J.result,
      (∀ᶠ x in J.result.sourceFilter, Q.input x = M.input (J.openInput.input x)) ∧
      (M.Paid (exponentCoordinates D.m ν) →
        Q.Paid (exponentCoordinates J.result.m (raiseExponent J.openInput.node ν))) := by
  obtain ⟨q, hq, g, clock, same, pass, step, deep, eq, cost⟩ := J.earlier old M.member
  refine ⟨M.transport hq old J.openInput.uncut g same pass step deep, ?_, cost⟩
  filter_upwards [eq] with x hx
  exact (M.paired.comp_project g _).trans (congrArg M.paired.project hx)

variable {j : ScheduledPreparedPosition source (E.n+E.k)}
  {w : Fin (j.before.d+1)} {extra order target : ℕ} {X : ScheduledTransverseInput j.before D w extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (L : ScheduledComparedLift E D j X ν r s order target) (Z : L.result.Correction)

/-- The corrected chart has the very earlier occurrence, with
its input read through the completed map. The negative exponents
after that occurrence are bounded at the current width.
Source: `05-elimination.tex:233–269,387–400,436–461,649–673`. -/
def corrected : Mark V Z.result :=
  ⟨_, L.corrected_position Z M.position M.member, M.paired, M.readings, M.transverse, M.solved, M.passive, M.history⟩

theorem corrected_input (x : Space (Z.result.n+Z.result.k)) :
    (M.corrected L Z).input x = M.input (L.complete.map x) := rfl

theorem corrected_paid (paid : M.Paid (exponentCoordinates D.m ν)) :
    (M.corrected L Z).Paid L.pair.width :=
  L.corrected_charge Z paid

end Mark

#print axioms Mark.calibrated
#print axioms Mark.corrected
#print axioms Mark.corrected_input
#print axioms Mark.corrected_paid

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
