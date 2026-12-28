import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterScalar
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledQuotientPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The positive normalized field on the completed chart -/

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


variable {R} {D : ScheduledPreparedEndpoint source} {extra order target : ℕ}
  {X : ScheduledTransverseInput R.position.before D (R.paired.slot V.widthSlot) extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (L : ScheduledComparedLift E D R.position X ν r s order target)
  (Z : L.result.Correction)


open private ScheduledComparedLift.before from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast

theorem corrected_quotient (formation : ScheduledPreparedFormationOn source)
    {K : ℝ} (pos : 0 < K) (bound : ∀ᶠ x in L.result.sourceFilter,
      |(Y i).value (R.paired.project (L.physical x)) / monomialValue L.result.field L.pair.width x ^ p| ≤ K) :
    ∃ (a : Fin (Z.result.d+1)) (read : ScheduledPreparedState.Reading Z.result.slots Z.result.anchors
      (value Z.result.slots (scheduledQuotient Z.result a L.pair.width p))),
      (read.next.fields read.slot).Positive ∧ Nonempty (OrdinaryPacketLimit (read.next.fields read.slot)) ∧
      ∀ᶠ x in Z.result.sourceFilter, value Z.result.slots (scheduledQuotient Z.result a L.pair.width p)
        =ᶠ[𝓝 x] fun y => (Y i).value (R.paired.project (L.physical y)) /
          monomialValue L.result.field L.pair.width y ^ p := by
  obtain ⟨a, read⟩ := original_slot (R := R) L Z i
  have cost : ∀ᶠ x in Z.result.sourceFilter, |(Z.result.slots a).value x /
      monomialValue Z.result.field L.pair.width x ^ p| ≤ K := by
    filter_upwards [read, (ScheduledComparedLift.before Z L.pair.uncut).eventually bound] with x h b
    rw [h.self_of_nhds]
    exact b
  obtain ⟨out, ok, limit⟩ := scheduledQuotient_positive formation Z.result a L.pair.width p pos cost
  refine ⟨a, out, ok, limit, ?_⟩
  filter_upwards [read] with x h
  filter_upwards [h] with y eq
  exact (scheduledQuotient_read Z.result a L.pair.width p y).trans
    (congrArg (· / monomialValue L.result.field L.pair.width y ^ p) eq)

#print axioms corrected_quotient

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
