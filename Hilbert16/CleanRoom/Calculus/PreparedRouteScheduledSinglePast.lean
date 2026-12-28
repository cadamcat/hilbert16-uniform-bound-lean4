import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlainSteps
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleCompose
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixAnalytic
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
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
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Earlier center inputs after a first-order substitution -/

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

open Hilbert16.FlagSequences


variable {D : ScheduledPreparedEndpoint source}
    {w : Fin (D.d+1)} {ν : FlagExponent D.m} {r : Space D.n → ℝ}
    (G : ScheduledRatioGraph D w ν r)
    {g : ScheduledPreparedRetention E D} {s : ℕ → ℕ}

/-- The earlier physical input still factors through the actual
first-order graph on a neighborhood of each selected input.
The same selection serves all subsequent denominator bounds.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:264–281,710–729,799–816`. -/
theorem first_graph (old : E.NoCut)
    (whole : g.Chronological s (fun _ _ h => h.LeadingComparison))
    (samples : g.ExactSamples s) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (Q : V.Past (G.result.selectAnchors t ht)),
      Q.clock = R.clock ∘ s ∘ G.chart.subsequence ∘ t ∧
      (∀ᶠ x in G.result.sourceFilter, Q.mark.input =ᶠ[𝓝 x] R.mark.input ∘ G.projection g) ∧
      ∀ β, R.mark.Paid β →
        ChargedSince (G.result.selectAnchors t ht) (Q.position.before.path.length+1)
          (extendScaleCoefficient g.node β) := by
  obtain ⟨P, eq, pay⟩ := R.mark.retest whole old
  let z : ScheduledPreparedPosition source (G.result.n+G.result.k) :=
    ⟨P.position.before, P.position.instruction, P.position.input ∘ G.chart.map,
      P.position.index ∘ G.chart.subsequence, P.position.strict.comp G.chart.strictMono⟩
  let M : Mark V G.result :=
    ⟨z, G.plain.prior _ P.member, P.paired, P.readings, P.transverse, P.solved, P.passive, P.history⟩
  have good := whole.noCut old
  have read : ∀ᶠ x in G.result.sourceFilter, M.input =ᶠ[𝓝 x] R.mark.input ∘ G.projection g := by
    obtain ⟨i, hi⟩ := G.position
    filter_upwards [(G.inputs good).eventually eq, (G.uncut good).source_inside] with x h hx
    have an : AnalyticAt ℝ G.chart.map x := G.result.position_analytic hi _ hx
    exact an.continuousAt.eventually h
  let u := R.clock ∘ s ∘ G.chart.subsequence
  have hu : StrictMono u := R.strict.comp (whole.1.strict.comp G.chart.strictMono)
  have idx : G.result.chain.index = V.ambient.index ∘ u := by
    refine G.index.trans (funext fun a => ?_)
    exact (samples.clock _).trans (congrFun R.indices _)
  have hit : ∀ᶠ a in atTop, M.input (G.result.anchors.point a) = V.line.center (u a) := by
    filter_upwards [(G.result.near_self.tendsto_source strictMono_id).eventually read] with a h
    refine h.self_of_nhds.trans ?_
    have point : G.projection g (G.result.anchors.point a) = E.anchors.point (s (G.chart.subsequence a)) := by
      rw [ScheduledRatioGraph.projection, Function.comp_apply, G.anchors, G.chart.exact_hit, samples.hit]
    rw [Function.comp_apply, point]
    exact R.center _
  obtain ⟨t, ht, Q, tick, length, input⟩ := M.finish hu idx hit
  refine ⟨t, ht, Q, tick, ?_, ?_⟩
  · rw [input]
    exact read
  · intro β paid
    rw [length]
    exact ((pay β paid).plain G.plain).plain (PlainExtension.select G.result.chain t ht)

#print axioms first_graph

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
