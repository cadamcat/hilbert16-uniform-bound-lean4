import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledActiveSquare
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFlatUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReady
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRequest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlainCorrection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlainSteps
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestIdentity
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleExits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisitInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisitRecords
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Charging the same denominators on the passive chart -/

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


open private ScheduledPreparedRetention.identity_exponent from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestIdentity

namespace Terminal.Visit

variable {R} {i : Fin (E.d+1)} {h : R.Request i V.width.value}
    {D : (at_active h).Supply} {I : (at_active h).Occurrence D} (J : Visit I)

theorem power (β : Space E.m) (a : ℕ) :
    monomialValue J.result.field (extendScaleCoefficient D.paired.node β) (J.result.anchors.point a) =
      monomialValue E.field β (E.anchors.point (J.index a)) := by
  change monomialValue D.chart.field (extendScaleCoefficient D.paired.node β)
    (D.chart.anchors.point (D.s (J.t a))) = _
  have level : ∀ j : Fin E.m, D.chart.field.scale (D.chart.anchors.point (D.s (J.t a)))
      (D.paired.node j) = E.field.scale (E.anchors.point (J.index a)) j := by
    intro j
    exact (D.samples.scale (D.s (J.t a)) j).trans
      (congrArg (fun y => E.field.scale y j) (D.kept (D.s (J.t a))))
  let e : Fin E.m ↪o Fin D.chart.m := D.paired.node
  exact congrArg (fun r : ℝ => Real.exp (-r)) ((extendScaleCoefficient_sum e β
    (D.chart.field.scale (D.chart.anchors.point (D.s (J.t a))))).trans
    (Finset.sum_congr rfl fun j _ => congrArg (β j * ·) (level j)))

theorem paid (old : R.PaidIn (V.width.value ∘ R.clock)) :
    J.past.PaidIn J.records.ρ := by
  obtain ⟨β, K, cost, cap⟩ := old
  refine ⟨extendScaleCoefficient D.paired.node β, 2*K, ?_, ?_⟩
  · have c := (show ChargedSince E (R.position.before.path.length+1) β from cost).plain
      (correction_plain D.base)
    exact (I.costs β c).plain (PlainExtension.select D.chart.chain _ (D.strict.comp J.strict))
  · filter_upwards [J.price, J.strict_index.tendsto_atTop.eventually cap] with j le bound
    rw [pow_mul, J.power]
    exact (pow_le_pow_left₀ (pow_pos (J.records.positive j) _).le le K).trans bound

/-- All earlier positions, including any previous completed
promotions, retain their original numerical power bounds after
one common rescaling of the floor.
Source: `05-elimination.tex:636–658,687–705,984–1028`. -/
theorem answer {μ : FlagExponent I.position.before.m} {M k' N q : ℕ} (a : ℕ)
    (S : Rows V q) (ready : R.Ready S (V.width.value ∘ R.clock) N)
    (flat : J.past.Flat μ M) : Nonempty (Answer I μ M k' (2*N) a) := by
  obtain ⟨cost, X, bound⟩ := ready
  have size : J.result.n + J.result.k = E.n + E.k + 1 := D.size
  have le : E.k ≤ J.result.k := by
    change D.base.result.k ≤ D.chart.k
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding D.paired.free.toEmbedding
  have degree := h.degree
  have eq := h.size
  have count := X.cardinal
  refine ⟨⟨J.result, J.past, J.records, J.graphRecipe, J.uncut, J.family, by omega, by omega, ?_,
    J.paid cost, q, S, by omega, J.inverse S X bound, J.accurate a, J.derivative S a,
    J.records.prefixes J.uncut k'⟩⟩
  have equal : raiseExponent J.records.g.node μ = μ := by
    change raiseExponent (ScheduledPreparedRetention.identity I.position.before).node μ = μ
    exact ScheduledPreparedRetention.identity_exponent _ _
  rw [equal]
  exact flat

end Terminal.Visit

#print axioms Terminal.Visit.power
#print axioms Terminal.Visit.paid
#print axioms Terminal.Visit.answer

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
