import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterBoundedLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterJetClock
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOriginal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOutput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSlotOrder
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterVisibleCosts
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebaseFamilies
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotTurn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
import Hilbert16.Retest.PrefixSupport
/-! # The smaller-order numerical continuation on the actual chart -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route


open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space (n + 1)} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) b} {B : PacketRegimeWitness (Y 0).core}


open Hilbert16.Retest Hilbert16.EliminationCharts

variable {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d+1)} {G : ScheduledLeading H.endpoint i} {p : ℕ}

namespace ScheduledDirection

variable (U : ScheduledDirection G p)


open scoped Topology

namespace Center

open ScheduledEvenCenter.VisibleCall.Past

variable {U} {δ : NumericalWidth} {C : U.Center δ}
  {E : ScheduledPreparedEndpoint source} {R : C.call.Past E} (out : R.Output)

include out in
theorem lift (laws : ScheduledPreparedRouteLaws source) (all : ScheduledRebaseFamilies source)
    (uncut : H.endpoint.NoCut) (total : E.n + E.k = n+k) (sees : Visible C.call.width (scheduledSamples C.call.lower C.call.slot)) :
    Nonempty R.Lift :=
  out.lift_visible laws all (U.uncut uncut) C.high (fun _ pos le => Nat.dvd_factorial pos le)
    (Nat.factorial_pos p) U.analytic U.coefficient U.top total sees (C.choice.imp And.left And.right)

variable (J : R.Lift)

def selected := U.clock ∘ J.actual.atInput

theorem strict : StrictMono (selected J) := U.strict.comp J.actual.atInput_strict

theorem hit (a : ℕ) :
    U.input (R.paired.project (J.actual.replay.physical (J.result.anchors.point a))) =
      B.point (selected J a) := (congrArg U.input (J.hits a)).trans (U.hit _)

theorem index : J.result.chain.index = H.index ∘ selected J := J.index

theorem visible_width (formation : ScheduledPreparedFormationOn source) :
    Visible (alongFloor δ (selected J) (strict J)) J.actual.value :=
  J.actual_visible formation (visible_parent C.choice)

theorem value_bound (formation : ScheduledPreparedFormationOn source) (uncut : H.endpoint.NoCut)
    (order : G.Order p) :
    ∀ᶠ a in atTop, |scheduledSamples H.endpoint i (selected J a)| ≤ J.actual.value a := by
  filter_upwards [(strict J).tendsto_atTop.eventually (G.costs formation uncut order),
    J.bounded_input formation C.high] with a first second
  exact first.2.trans ((congrArg (fun r : ℝ => |r|) (U.normalized_samples _).symm).trans_le second)

set_option maxHeartbeats 800000 in
/-- The original numerical task reduces at the corrected physical
hit. The exponent after the change includes the original leading
monomial and the full power of the lifted width.
Source: `05-elimination.tex:790–816,818–834`. -/
theorem smaller (formation : ScheduledPreparedFormationOn source) :
    ∃ h : Fin (J.result.d+1), (∀ᶠ a in atTop,
        scheduledSamples J.result h a = scheduledSamples H.endpoint i (selected J a)) ∧
      ((J.result.slots h).core.tree.array.IsZero ∨
        ∃ L : ScheduledLeading J.result h,
          L.exponent = restoredExponent (R := R) J.actual.replay J.actual.correction
            (exponentCoordinates m G.exponent) ∧
          (L.germ J.result.b ≠ 0 ∨ ∃ r < p, L.Order r)) := by
  obtain ⟨h, read, samples⟩ := J.same_slot i.castSucc
  refine ⟨h, ?_, J.reduced.slot_order formation (exponentCoordinates m G.exponent)
    U.factorization (h := h) (read.mono fun _ eq => eq.self_of_nhds)⟩
  filter_upwards [samples] with a h
  exact h.trans ((U.original_slot i _ (U.turn.regime.admissible _)).trans (congrArg (Y i).value (U.hit _)))

end Center

#print axioms Center.lift
#print axioms Center.strict
#print axioms Center.hit
#print axioms Center.index
#print axioms Center.visible_width
#print axioms Center.value_bound
#print axioms Center.smaller

end ScheduledDirection

end Hilbert16.CleanRoom.Route
