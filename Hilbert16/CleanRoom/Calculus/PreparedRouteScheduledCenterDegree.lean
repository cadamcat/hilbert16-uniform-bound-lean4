import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Input count and initial test of the lifted chart -/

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

namespace Independent.Realized

open Hilbert16.OneRateLayers

variable {R} {ρ : ℕ → ℝ} {U : R.Independent ρ}
  {q N t order : ℕ} {W : Lower E R.position q} (J : U.Realized W N order t)

theorem initial :
    ∃ S : FlagSaturation (packetOrdinaryFlag U.input.field.core U.input.anchors),
      ScheduledRebasedStart S J.correction.result := by
  obtain ⟨S, h⟩ := U.prepared.current
  exact ⟨S, h.of_initial (J.correction.initial.trans J.replay.initial)⟩

theorem free_count : J.correction.result.k = U.input.k := by
  have before := J.correction.result.chain.initial_signature
  rw [J.correction.initial.trans J.replay.initial] at before
  exact before.2.1.symm.trans (U.prepared.result.chain.initial_signature.2.1.trans U.prepared.count)

/-- Adding one independent degree to the center calculation
keeps the total number of inputs and increases the ordinary count
by at most one relative to the center. This covers the case in
which the replacement itself is free.
Source: `05-elimination.tex:103–135,233–245,627–635,750–767,818–834`. -/
theorem degree (one : U.input.n + U.input.k = R.position.before.n + R.position.before.k + 1) :
    J.correction.result.n + J.correction.result.k = E.n + E.k + 1 ∧
      J.correction.result.n ≤ E.n + 1 := by
  have ord : R.position.before.n ≤ U.input.n := by
    change U.change.result.n ≤ U.input.n
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding U.paired.ordinary
  have free : R.position.before.k ≤ U.input.k := by
    change U.change.result.k ≤ U.input.k
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding U.paired.free.toEmbedding
  have old := (scheduled_suffix_free R.member).1
  have size : J.correction.result.n = 0 + (U.input.n - R.position.before.n) + E.n := J.replay.size
  rw [J.free_count, size]
  omega

end Independent.Realized

#print axioms Independent.Realized.initial
#print axioms Independent.Realized.free_count
#print axioms Independent.Realized.degree

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
