import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterIndependent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayRatios
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleInstances
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleParent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleValues
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthGraph
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Conditioned center outputs in the two first-order cases -/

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


open Hilbert16.OneRateLayers

variable {q : ℕ} (S : Rows V q) {w : Fin (E.d+1)} (z : Fin E.n)
    (B : ScheduledRatioGraph.Slice E z q)
    (fixed : ∀ v i, B.vary v (Fin.natAdd E.n (E.oldFree i)) = 0)
    {N : ℕ}

def PaidIn (ρ : ℕ → ℝ) : Prop :=
  ∃ (β : Space E.m) (K : ℕ), R.mark.Paid β ∧
    ∀ᶠ a in atTop, ρ a ^ K ≤ monomialValue E.field β (E.anchors.point a)

def ConditionedAt (R : V.Past E) (q : ℕ) (ρ : ℕ → ℝ) (N : ℕ) : Prop :=
  R.Denominators ρ ∧ ∃ W : Lower E R.position q, Covers (R := R) W ∧ W.Conditioned ρ N

set_option maxHeartbeats 600000 in
theorem visible_first {δ : NumericalWidth} (current : ScheduledCurrentRetest E)
    (laws : ScheduledPreparedRouteLaws source) (graph : E.GraphRecipe) (uncut : E.NoCut)
    (transverse : ScheduledTransverse E w) (visible : Visible δ (scheduledSamples E w))
    (last : z.val+1 = E.n)
    (old : (R.square S B.vary B.unit fixed).Conditioned (fun a => |scheduledSamples E w a|) N)
    (paid : R.PaidIn (fun a => |scheduledSamples E w a|)) :
    ∃ (Y : ScheduledPromotionReplay E (packetOrdinaryFlag E.field.core E.anchors) (scheduledSamples E w))
      (U : Y.Calibrated) (G : U.Solution w),
      ScheduledRebasedStart Y.extension G.result ∧ G.result.NoCut ∧ G.result.n ≤ E.n ∧
      (E.chain.Through → G.result.chain.Through) ∧
      ∃ (t : ℕ → ℕ) (ht : StrictMono t) (Q : V.Past (G.result.selectAnchors t ht)),
        Q.clock = R.clock ∘ G.selected ∘ t ∧
        Q.ConditionedAt q (fun a => |scheduledSamples E w (G.selected (t a))|) (2+N) := by
  obtain ⟨Y, U, G, prior, ok, size, hit, _, bound⟩ :=
    current.first_visible laws graph uncut transverse visible
  obtain ⟨K, hK, bound⟩ := bound z last B
  refine ⟨Y, U, G, prior, ok, size, hit, ?_⟩
  exact R.first_parent S G.ratioGraph z B fixed uncut Y.history Y.samples last (J := 2)
    old paid ⟨K, hK, bound.mono fun _ h => h.2.2⟩

set_option maxHeartbeats 600000 in
theorem thickness_first {ν : FlagExponent E.m} {M : ℕ}
    (U : ScheduledThicknessOpening E w ((M+1) • ν) 0)
    (formation : ScheduledPreparedFormationOn source) (uncut : E.NoCut) (positive : 0 < ν)
    (last : z.val+1 = E.n)
    (old : (R.square S B.vary B.unit fixed).Conditioned (E.field.monomial ν ∘ E.anchors.point) N)
    (paid : R.PaidIn (E.field.monomial ν ∘ E.anchors.point)) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (Q : V.Past (U.solved.result.selectAnchors t ht)),
      Q.clock = R.clock ∘ U.selected ∘ t ∧
      Q.ConditionedAt q (E.field.monomial ν ∘ E.anchors.point ∘ U.selected ∘ t) (M+1+N) := by
  have whole := U.retest.history
  rw [U.clock, Function.id_comp] at whole
  exact R.first_parent S U.ratioGraph z B fixed uncut whole U.samples last (J := M+1)
    old paid (U.sample_inverse formation uncut positive z last B)

#print axioms visible_first
#print axioms thickness_first

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
