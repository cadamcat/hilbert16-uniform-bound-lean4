import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayIdentify
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySeparation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.Retest.PrefixSupport
/-! # Physical tracks at the center and at the current input -/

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


open private ScheduledComparedLift.Coordinates.projected_near from
  Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayIdentify

theorem upper_near (uncut : E.NoCut) {s : ℕ → ℕ} (strict : StrictMono s)
    {z : ℕ → Space (R.position.before.n+R.position.before.k)}
    (near : R.position.before.NearSamples (R.position.index ∘ s) z) :
    H.endpoint.NearSamples (V.line.clock ∘ R.clock ∘ s) (R.paired.project ∘ z) := by
  have refs : R.position.before.NearSamples (R.position.index ∘ s) (R.target ∘ s) :=
    fun ε pos => strict.tendsto_atTop.eventually (R.near_target uncut _ pos)
  have projected : V.ambient.endpoint.NearSamples (R.clock ∘ s) (R.paired.project ∘ z) :=
    ScheduledComparedLift.Coordinates.projected_near (p := R.position)
      R.paired refs near (fun j => R.project_target (s j))
  intro ε pos
  filter_upwards [projected _ pos] with a on
  have eq : V.ambient.endpoint.anchors.point (R.clock (s a)) = B.point (V.line.clock (R.clock (s a))) :=
    (V.line_hit _).symm.trans (V.line.actual _)
  refine ⟨mem_ball.mpr ?_, fun j => ?_⟩
  · change dist (R.paired.project (z a)) (B.point (V.line.clock (R.clock (s a)))) < ε
    rw [← eq]
    exact mem_ball.mp on.1
  · exact (on.2 j).trans (congrFun eq _)

theorem center_near (uncut : E.NoCut) {s : ℕ → ℕ} {z : ℕ → Space (E.n+E.k)}
    (strict : StrictMono s) (near : E.NearSamples s z) :
    H.endpoint.NearSamples (V.line.clock ∘ R.clock ∘ s) (R.mark.input ∘ z) :=
  R.upper_near uncut strict ((E.chain.suffix_balls uncut R.position R.member).map_near near strict)

variable {R} {D : ScheduledPreparedEndpoint source} {extra order target : ℕ}
  {X : ScheduledTransverseInput R.position.before D (R.paired.slot V.widthSlot) extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (L : ScheduledComparedLift E D R.position X ν r s order target)

theorem physical_near (tick : X.clock = R.position.index ∘ s)
    {t : ℕ → ℕ} {z : ℕ → Space (L.result.n+L.result.k)}
    (strict : StrictMono t) (near : L.result.NearSamples t z) :
    H.endpoint.NearSamples (V.line.clock ∘ R.clock ∘ L.pair.clock ∘ t)
      (R.paired.project ∘ L.physical ∘ z) := by
  have clock : X.clock ∘ L.clock = R.position.index ∘ L.pair.clock := by rw [tick, L.indices]; rfl
  have old := L.physical_source.map_near near strict
  rw [clock] at old
  exact R.upper_near L.pair.center (L.pair.strict.comp strict) old

#print axioms upper_near
#print axioms center_near
#print axioms physical_near

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
