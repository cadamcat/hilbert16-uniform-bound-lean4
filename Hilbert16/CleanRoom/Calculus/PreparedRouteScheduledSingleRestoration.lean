import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRepresents
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRequest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterUnitExit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayRatios
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleCompose
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleInstances
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleValues
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthGraph
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.EliminationNormalization.LeadingNormalization
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The visible unit after restoring the old factor on a promotion -/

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


variable {w : Fin (E.d+1)} {Y₀ : ScheduledPromotionReplay E
  (packetOrdinaryFlag E.field.core E.anchors) (scheduledSamples E w)}
  {U : Y₀.Calibrated} (G : U.Solution w)

namespace Promotion

def oldFactor (ξ : FlagExponent E.m) : FlagExponent G.result.m :=
  raiseExponent G.chart.oldNode (raiseExponent Y₀.paired.node ξ)

theorem nonnegative {ξ : FlagExponent E.m} (pos : 0 ≤ ξ) : 0 ≤ oldFactor G ξ := by
  have h := (raiseExponent_strictMono Y₀.paired.node).monotone pos
  change raiseExponentAdd Y₀.paired.node 0 ≤ _ at h
  rw [map_zero] at h
  have h' := (raiseExponent_strictMono G.chart.oldNode).monotone h
  change raiseExponentAdd G.chart.oldNode 0 ≤ _ at h'
  rwa [map_zero] at h'

theorem pullback (uncut : E.NoCut) (ξ : FlagExponent E.m) :
    ∀ᶠ x in G.result.sourceFilter,
      G.result.field.monomial (oldFactor G ξ) x =
        E.field.monomial ξ (G.ratioGraph.projection Y₀.paired x) ∧
      (G.result.slots (G.slot (Y₀.paired.slot w))).value x =
        (E.slots w).value (G.ratioGraph.projection Y₀.paired x) := by
  have ok := Y₀.history.noCut uncut
  have read := Y₀.paired.source_readings Y₀.history.1 uncut ok
  have input : Tendsto G.chart.map G.result.sourceFilter Y₀.result.sourceFilter := G.ratioGraph.inputs ok
  filter_upwards [(G.uncut ok).source_inside, input.eventually read] with x hx h
  refine ⟨?_, (G.reads _ x hx).trans (h.self_of_nhds.value _)⟩
  refine Eq.trans ?_ (h.self_of_nhds.monomial ξ)
  unfold oldFactor
  let η := raiseExponent Y₀.paired.node ξ
  change G.result.field.monomial (raiseExponent G.chart.oldNode η) x =
    Y₀.result.field.monomial η (G.chart.map x)
  simp only [RealPacketField.monomial, raiseExponent, exponentCoordinates_ofCoordinates,
    extendScaleCoefficient_sum]
  exact congrArg (fun t : ℝ => Real.exp (-t)) (Finset.sum_congr rfl fun j _ =>
    congrArg (exponentCoordinates Y₀.result.m η j * ·) (G.chart.current_scale x hx j))

variable {t : ℕ → ℕ} {ht : StrictMono t} (Q : V.Past (G.result.selectAnchors t ht))

/-- The factor on the old slot is evaluated at the actual
projected arguments. Its product with the promotion monomial
has a nonzero limiting quotient on the entire selected product.
Source: `05-elimination.tex:103–135,627–635,687–729`. -/
theorem restored (formation : ScheduledPreparedFormationOn source) (uncut : E.NoCut)
    (transverse : ScheduledTransverse E w)
    (read : ∀ᶠ x in G.result.sourceFilter,
      Q.mark.input =ᶠ[𝓝 x] R.mark.input ∘ G.ratioGraph.projection Y₀.paired)
    {ξ : FlagExponent E.m} (pos : 0 ≤ ξ)
    (factor : ∀ᶠ x in E.sourceFilter, R.centerSum x = E.field.monomial ξ x * (E.slots w).value x) :
    let D := G.result.selectAnchors t ht
    ∃ (μ : FlagExponent D.m) (v : ℝ), 0 < μ ∧ v ≠ 0 ∧
      Tendsto (fun x => Q.centerSum x / D.field.monomial μ x) D.sourceFilter (𝓝 v) := by
  obtain ⟨first, f, an, coeff, nz⟩ := G.leading_unit formation transverse
  let j := G.slot (Y₀.paired.slot w)
  let Z : ScheduledLeading G.result j := ⟨G.exponent, first, f, an, coeff⟩
  have ok := Y₀.history.noCut uncut
  have good := G.uncut ok
  have sends : Tendsto (G.ratioGraph.projection Y₀.paired) G.result.sourceFilter E.sourceFilter :=
    (Y₀.paired.project_source Y₀.history.1).comp (G.ratioGraph.inputs ok)
  refine ⟨oldFactor G ξ + G.exponent, f G.result.b,
    add_pos_of_nonneg_of_pos (nonnegative G pos) G.exponent_positive, nz, ?_⟩
  have move := (selected_moves G.result good t ht).2
  suffices hh : Tendsto (fun x => Q.centerSum x / G.result.field.monomial (oldFactor G ξ + G.exponent) x)
      G.result.sourceFilter (𝓝 (f G.result.b)) from hh.comp move
  refine (Z.limit formation good).congr' ?_
  filter_upwards [read, sends.eventually factor, pullback G uncut ξ] with x eq old h
  have same : Q.centerSum x = R.centerSum (G.ratioGraph.projection Y₀.paired x) :=
    congrArg (total (Y := Y) (i := i) (p := p) (l := l)) eq.self_of_nhds
  change (G.result.slots j).value x / G.result.field.monomial G.exponent x =
    Q.centerSum x / G.result.field.monomial (oldFactor G ξ + G.exponent) x
  rw [same, old, ← h.1, ← h.2, Hilbert16.EliminationNormalization.monomial_add]
  exact (mul_div_mul_left _ _ (Real.exp_pos _).ne').symm

end Promotion

#print axioms Promotion.nonnegative
#print axioms Promotion.pullback
#print axioms Promotion.restored

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
