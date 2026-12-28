import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPastExtension
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPastRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessRead
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The exact opening of the selected lower width -/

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

namespace Fit

variable {R} {ν : FlagExponent E.m} {c : ℝ} (U : R.Fit ν c) (W : U.Opening)

/-- The physical selection, the reference hit, and the width and
parameter readings of the same regular thickness graph.
Source: `05-elimination.tex:233–269,345–352,387–400,750–767`. -/
def ValidOpening : Prop :=
  let sub := U.selected ∘ W.selected
  StrictMono sub ∧ W.solved.result.chain.index = E.chain.index ∘ sub ∧
  W.solved.result.n = R.position.before.n ∧ W.solved.result.NoCut ∧
  (V.ambient.Through → W.solved.result.chain.Through) ∧
  (∀ a, W.retest.paired.project (W.solved.chart.map (W.solved.result.anchors.point a)) =
    R.target (sub a)) ∧
  0 < W.exponent ∧
  Tendsto (fun a => W.solved.result.field.monomial W.exponent (W.solved.result.anchors.point a) /
    preparedCenterRoot E.field ν l (E.anchors.point (sub a))) atTop (𝓝 1) ∧
  ∃ j : Fin W.solved.result.n, j.val = 0 ∧
    ∀ x ∈ W.solved.result.field.core.realDomain,
      (W.solved.result.slots (W.solved.slot (W.retest.paired.slot (R.paired.slot V.widthSlot)))).value x =
        (c + packetOrdinaryInput x j) * W.solved.result.field.monomial W.exponent x

set_option maxHeartbeats 800000 in
theorem opening_properties : U.ValidOpening W := by
  unfold ValidOpening
  refine ⟨U.strict.comp W.strict, ?_, ?_, W.uncut U.uncut, ?_, ?_, W.exponent_pos U.positive, ?_, ?_⟩
  · exact W.index.trans (congrArg (fun f => f ∘ W.selected) U.rootClock)
  · exact W.dimension
  · exact fun old => W.through (U.through old)
  · exact fun a => (W.hit a).trans (U.points _)
  · refine (U.ratio.comp W.strict.tendsto_atTop).congr fun a => ?_
    exact congrArg (· / preparedCenterRoot E.field ν l (E.anchors.point (U.selected (W.selected a))))
      (W.sample_width a).symm
  · exact W.parameter R.transverse

#print axioms opening_properties

end Fit

/-- Starting with the visible unit of the lower call, fit the
thickness to the original physical arguments at the very position
that carries all of its nodes. The resulting graph keeps every
reference record, a strict width, and one independent parameter.
All the readings are on the same further selection.
Source: `05-elimination.tex:233–269,345–352,387–400,737–767`. -/
theorem center_width_graph (exactData : V.ExactData) (laws : ScheduledPreparedRouteLaws source) (family : ScheduledRetestFamily E)
    (graph : E.GraphRecipe) (uncut : E.NoCut) (high : 1 < p) (hl : 0 < l)
    (h : Fin (E.d + 1)) (hits : ∀ a, scheduledSamples E h a = scheduledSamples V.lower V.slot (R.clock a))
    (small : Tendsto (scheduledSamples V.lower V.slot) atTop (𝓝 0))
    (ν : FlagExponent E.m) (first : FirstPairedExponent (E.slots h).core ν)
    {g : Space E.n → ℝ} (an : AnalyticAt ℝ g E.b)
    (coeff : ((E.slots h).core.tree.array true).coeff ν = realCoefficientGerm g an)
    (nonzero : g E.b ≠ 0) :
    0 < ν ∧ ∃ (c : ℝ) (U : R.Fit ν c) (W : U.Opening), U.ValidOpening W := by
  have fit := R.fit_of_unit exactData laws.formation family graph uncut high hl h hits small ν first an coeff nonzero
  refine ⟨fit.1, ?_⟩
  obtain ⟨c, ⟨U⟩⟩ := fit.2
  obtain ⟨W⟩ := U.open_graph laws
  exact ⟨c, U, W, U.opening_properties W⟩

#print axioms center_width_graph

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
