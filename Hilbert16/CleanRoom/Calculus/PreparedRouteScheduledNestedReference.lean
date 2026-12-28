import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSampleDist
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFollowReference
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledProjectedLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRealizedInputs
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
/-! # The lower reference after restoring the last physical coordinate -/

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


namespace Terminal.Records

variable {T₀ : Terminal V} {D : T₀.Supply} {I : T₀.Occurrence D}
    {R} (J : Records I R)

def projectRecords (x : Space (R.position.before.n+R.position.before.k)) :
    Space (T₀.mark.position.before.n+T₀.mark.position.before.k) :=
  I.paired.project (J.g.project x)

theorem active_target (a : ℕ) :
    dist (J.projectRecords (R.target a)) (T₀.physical (J.terminalIndex a)) =
      dist (J.projectRecords (R.position.input (E.anchors.point a))) (T₀.center (J.terminalIndex a)) := by
  have pass := I.paired.comp_passive J.g I.matched.2.2.1 J.pass
  have eq : R.clock a = T₀.clock (J.terminalIndex a) := congrFun J.clock a
  unfold projectRecords physical target
  rw [← I.paired.comp_project J.g, ← I.paired.comp_project J.g, eq]
  exact scheduled_project_line (I.paired.comp J.g) R.paired T₀.mark.paired pass
    R.passive T₀.mark.passive (Fin.last n) rfl _ _ _

theorem inserted_target (a : ℕ) :
    R.target a (J.g.position I.parameter) = R.position.input (E.anchors.point a) (J.g.position I.parameter) :=
  R.paired.line_fixed _ _ _ _ (fun h => J.fresh ⟨_, h.symm⟩)

theorem active_frozen (a : ℕ) (x : Space (R.position.before.n+R.position.before.k))
    (hit : R.paired.project x = V.ambient.endpoint.anchors.point (R.clock a)) (i) :
    J.projectRecords x (Fin.natAdd T₀.mark.position.before.n (T₀.mark.position.before.oldFree i)) =
      T₀.physical (J.terminalIndex a) (Fin.natAdd T₀.mark.position.before.n (T₀.mark.position.before.oldFree i)) := by
  apply ScheduledWidthProjection.same_free T₀.mark.paired
  exact (J.project x).symm.trans (hit.trans
    ((congrArg V.ambient.endpoint.anchors.point (congrFun J.clock a)).trans (T₀.project_physical _).symm))

theorem active_dist (x y : Space (R.position.before.n+R.position.before.k)) :
    dist (J.projectRecords x) (J.projectRecords y) ≤ dist x y :=
  (I.paired.project_dist _ _).trans (J.g.project_dist _ _)

end Terminal.Records
#print axioms Terminal.Records.active_target
#print axioms Terminal.Records.inserted_target
#print axioms Terminal.Records.active_frozen
#print axioms Terminal.Records.active_dist

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
