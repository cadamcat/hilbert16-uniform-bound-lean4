import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonCoordinates
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFollowReference
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveNear
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledProjectedLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReturned
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalCopy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalEntry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalMonomial
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Error in the physical reference from the retained center records -/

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


namespace Terminal.Promotion.Returned

variable {T₀ : Terminal V} {Q : T₀.Promotion} {I : Q.Earlier} {X : Realization I}
  {R} (J : Returned X R)

theorem target_parameter (a : ℕ) :
    J.g.project (R.target a) I.parameter = R.position.input (E.anchors.point a) J.η := by
  rw [J.g.project_eq]
  exact R.paired.line_fixed _ _ _ _ (fun h => J.fresh ⟨_, h.symm⟩)

private theorem including_parameter {E D : ScheduledPreparedEndpoint source}
    (p : ScheduledPreparedRetention E D) {ξ : Fin (D.n+D.k)}
    (only : ∀ i, i ∉ range p.position → i = ξ)
    {x y : Space (D.n+D.k)} {c : ℝ}
    (keep : dist (p.project x) (p.project y) ≤ c) (added : dist (x ξ) (y ξ) ≤ c) :
    dist x y ≤ c := by
  refine (dist_pi_le_iff (dist_nonneg.trans keep)).mpr fun i => ?_
  by_cases used : i ∈ range p.position
  · obtain ⟨j, rfl⟩ := used
    rw [p.project_eq] at keep
    exact (dist_le_pi_dist _ _ j).trans keep
  rw [only i used]
  exact added

/-- The displacement on the last coordinate cancels exactly.
Both the preassigned active records and the inserted coordinate
are measured at the requested accuracy. Later auxiliary variables
are unchanged.
Source: `05-elimination.tex:387–400,836–861,946–968`. -/
theorem reference_error (a : ℕ) {c : ℝ}
    (cost : dist (I.paired.project (J.g.project (R.position.input (E.anchors.point a))))
      (T₀.center (Q.base.index (X.s (J.t a)))) ≤ c)
    (param : dist (R.position.input (E.anchors.point a) J.η)
      (Q.endpoint.anchors.point (X.s (J.t a)) Q.parameter) ≤ c) :
    dist (R.target a) (J.ref a) ≤ c := by
  have balance : I.position.before.n + I.position.before.k =
      Q.position.position.before.n + Q.position.position.before.k + 1 :=
    (congrArg₂ Nat.add (common I).size.symm (common I).count.symm).trans Q.extension.balance
  have only := scheduled_only_extra I.paired balance I.extra
  have eq : reference I (X.s (J.t a)) I.parameter =
      Q.endpoint.anchors.point (X.s (J.t a)) Q.parameter :=
    (parameter_reference I _).trans (previous_entry I _ (Q.endpoint.anchors.admissible _))
  refine (ScheduledWidthProjection.fill_dist _ _ _).trans (including_parameter I.paired only ?_ ?_)
  swap
  ·
    rw [J.target_parameter, eq]
    exact param
  rw [physical_reference, ← I.paired.comp_project J.g]
  rw [← I.paired.comp_project J.g] at cost
  have pass := I.paired.comp_passive J.g I.matched.2.2.1 J.pass
  have step : V.line.step (R.clock a) = V.line.step (T₀.clock (Q.base.index (X.s (J.t a)))) :=
    congrArg V.line.step (congrFun J.clock a)
  unfold target
  rw [step]
  exact (scheduled_project_line (I.paired.comp J.g) R.paired T₀.mark.paired pass
    R.passive T₀.mark.passive (Fin.last n) rfl _ _ _).trans_le cost

end Terminal.Promotion.Returned

#print axioms Terminal.Promotion.Returned.target_parameter
#print axioms Terminal.Promotion.Returned.reference_error

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
