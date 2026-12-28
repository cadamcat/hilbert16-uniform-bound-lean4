import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRetained
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayEndpoint
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayIdentify
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPlaced
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.Retest.PrefixSupport
/-! # Correction at the actual selected physical inputs -/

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

variable {q h : ℕ} (G : L.Coordinates q h)

private theorem before_uncut (uncut : H.endpoint.NoCut) :
    C.center.ambient.endpoint.NoCut := by
  simp only [ScheduledDerivativeSection.ambient,
    ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path,
    ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path, ScheduledPreparedPosition.allSteps_append]
  exact ⟨⟨uncut, True.intro⟩, True.intro⟩

/-- Returning to the original coordinates uses the earlier regular
derivative equation. The record displacement and every selected
physical coordinate hold on the same corrected regime.
Source: `05-elimination.tex:383–400,750–767,847–861`. -/
theorem center_hit (uncut : H.endpoint.NoCut) (reach : G.Reaches R.paired)
    (indices : L.result.chain.index = E.chain.index ∘ L.pair.clock)
    {N t : ℕ}
    (sample : ∀ a, R.paired.project (X.input (L.reference a)) =
      V.ambient.endpoint.anchors.point (R.clock (L.pair.clock a)))
    (points : ∃ (M : ℝ) (y : ℕ → Space (L.result.n+L.result.k)), 0 < M ∧ L.result.NearSamples id y ∧
      ∀ᶠ a in atTop, G.Corrected N t M a (y a)) :
    ∃ (M : ℝ) (Z : L.result.Correction), 0 < M ∧ Z.result.GraphRecipe ∧ Z.result.NoCut ∧
      (H.Through → Z.result.chain.Through) ∧
      Z.result.chain.index = E.chain.index ∘ L.pair.clock ∘ Z.index ∧
      ∀ a, let j := Z.index a
           let y := Z.result.anchors.point a
           R.paired.project (L.physical y) = V.ambient.endpoint.anchors.point (R.clock (L.pair.clock j)) ∧
           G.Corrected N t M j y := by
  have ht := C.center.step.strict.comp (V.strict.comp (R.strict.comp L.pair.strict))
  have reg : ScheduledTransverse C.center.ambient.endpoint V.widthSlot :=
    ScheduledTransverse.of_regular C.center.ambient C.center.regular
  obtain ⟨M, Z, pos, graph, good, all, _⟩ :=
    G.placed R.paired R.passive reach (before_uncut (C := C) uncut)
      rfl reg R.readings ht sample points
  have index : Z.result.chain.index = E.chain.index ∘ L.pair.clock ∘ Z.index :=
    Z.clock.trans (congrArg (fun f => f ∘ Z.index) indices)
  refine ⟨M, Z, pos, graph, good, ?_, index, fun a => ⟨(all a).1, (all a).2.2⟩⟩
  intro through a
  change Z.result.chain.rootMap.map (Z.result.anchors.point a) = _
  rw [Z.chart, index, R.indices]
  exact (all a).2.1.trans (V.ambient_through through _)

#print axioms center_hit

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
