import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLaterWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalCopy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalEntry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalProjection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthProjection
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.PrefixSupport
/-! # The realized floor at the terminal chart -/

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


namespace Terminal.Promotion

variable {T₀ : Terminal V} {Q : T₀.Promotion} (I : Q.Earlier)

/-- The choice of an active extension is made before the
accuracy request. Both the equation at the physical reference and
the strict monomial on the active chart use the same indices.
Source: `05-elimination.tex:636–658,836–849,984–1016`. -/
structure Realization {T₀ : Terminal V} {Q : T₀.Promotion} (I : Q.Earlier) where
  s : ℕ → ℕ
  strict : StrictMono s
  change : I.position.before.Correction
  index : change.index = I.position.index ∘ s
  projection : ScheduledWidthProjection Q.extension.result change.result
  points : ∀ a, change.result.anchors.point a = reference I (s a)
  copy : ∀ a, projection.input (change.result.anchors.point a) = Q.extension.result.anchors.point (Q.sampled (s a))
  parameter : projection.entry Q.replacement = I.parameter
  exponent : FlagExponent Q.endpoint.m
  positive : 0 < exponent
  read : ∀ x ∈ Q.endpoint.field.core.realDomain, Q.endpoint.field.monomial exponent x =
    I.position.before.field.monomial (raiseExponent projection.node Q.extension.actualExponent) (I.position.input x)
  coefficients : HEq (exponentCoordinates I.position.before.m (raiseExponent projection.node Q.extension.actualExponent))
    (exponentCoordinates Q.endpoint.m exponent)
  limit : Tendsto (fun a => Q.endpoint.field.monomial exponent (Q.endpoint.anchors.point (s a)) /
    Q.width (s a)) atTop (𝓝 1)

set_option maxHeartbeats 1000000 in
theorem realize (formation : ScheduledPreparedFormationOn source) (high : 1 < p)
    (floor : V.TransverseFloor) : Nonempty (Realization I) := by
  obtain ⟨s, Z, W, hs, index, points, copy, param⟩ := earlier_projection I
  have ratio := projected_ratio I hs Z W points copy formation high floor
  have pos := raiseExponent_strictMono W.node Q.extension.actualExponent_positive
  change raiseExponentAdd W.node 0 < _ at pos
  rw [map_zero] at pos
  obtain ⟨ν, positive, read, coeff⟩ := scheduled_later_width (E := Q.endpoint) I.position I.member pos
  refine ⟨⟨s, hs, Z, index, W, points, copy, param, ν, positive, read, coeff, ?_⟩⟩
  exact ratio.congr fun a => congrArg (· / Q.width (s a)) (read _ (Q.endpoint.anchors.admissible _)).symm

end Terminal.Promotion

#print axioms Terminal.Promotion.realize

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
