import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonParameter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDisplacedRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledResidualDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Calibration at the retained terminal records -/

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


namespace Terminal

variable (T₀ : Terminal V)

/-- The saturation is selected at the physical reference. The
calculation on the projected anchors has the same initial test.
The one new coordinate agrees exactly at the corresponding indices.
Source: `05-elimination.tex:836–849,984–1016`. -/
structure Promotion (T₀ : Terminal V) where
  s : ℕ → ℕ
  strict : StrictMono s
  change : T₀.mark.position.before.Correction
  index : change.index = T₀.mark.position.index ∘ s
  atInput : change.result.chain.index = T₀.last.chain.index ∘ s
  graph : change.result.GraphRecipe
  old : change.result.NoCut
  points : ∀ a, change.result.anchors.point a = T₀.physical (s a)
  observed : ∀ a, scheduledSamples change.result (T₀.mark.paired.slot V.widthSlot) a = T₀.w (s a)
  extension : ScheduledPromotionReplay change.result
    (packetOrdinaryFlag change.result.field.core change.result.anchors) (T₀.w ∘ s)
  selected : extension.clock = extension.extension.subsequence
  start : ScheduledRebasedStart extension.extension extension.result
  calibrated : extension.Calibrated
  replacement : Fin (extension.result.n+extension.result.k)
  inserted : extension.Replacement replacement
  chart : ScheduledPreparedEndpoint source
  paired : ScheduledPreparedRetention T₀.last chart
  clock : ℕ → ℕ
  grows : StrictMono clock
  same : paired.sameInsertion extension.paired
  initial : chart.chain.initial = extension.result.chain.initial
  history : paired.Chronological (s ∘ (extension.clock ∘ extension.selected) ∘ clock)
    (fun _ _ g => g.LeadingComparison)
  samples : paired.ExactSamples (s ∘ (extension.clock ∘ extension.selected) ∘ clock)
  parameter : Fin (chart.n+chart.k)
  names : ScheduledSameInput extension.result chart replacement parameter
  extra : parameter ∉ range paired.position
  base : T₀.last.Correction
  actual : chart.Correction
  aligned : base.index = (s ∘ (extension.clock ∘ extension.selected) ∘ clock) ∘ actual.index
  kept : ∀ a, base.result.anchors.point a = T₀.last.anchors.point (base.index a)
  parameterValue : ∀ a, actual.result.anchors.point a parameter =
    extension.result.anchors.point (clock (actual.index a)) replacement
  hit : (paired.corrected base actual).ExactSamples id
  matched : (paired.corrected base actual).Chronological id (fun _ _ g => g.LeadingComparison)

set_option maxHeartbeats 800000 in
theorem promote (laws : ScheduledPreparedRouteLaws source) (floor : V.TransverseFloor) :
    Nonempty T₀.Promotion := by
  obtain ⟨s, Z, hs, idx, clock, graph, ok, points, read, Q, eq, start, ⟨cal⟩⟩ := T₀.calibrate floor
  obtain ⟨ξ, new⟩ := Q.replacement
  obtain ⟨_, _, _, _, init, _⟩ := T₀.last.chain.suffix_map _ T₀.mark.member
  obtain ⟨D, r, a, η, B, W, ha, ins, base, full, sampled, names, off, chosen, kept, value, hit, deep⟩ :=
    scheduled_common_parameter laws Q.history ok Q.samples (Z.initial.trans init) T₀.graph T₀.uncut
      hs clock new.fresh
  exact ⟨⟨s, hs, Z, idx, clock, graph, ok, points, read, Q, eq, start, cal, ξ, new, D, r, a, ha, ins,
    base, full, sampled, η, names, off, B, W, chosen, kept, value, hit, deep⟩⟩

end Terminal

#print axioms Terminal.promote

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
