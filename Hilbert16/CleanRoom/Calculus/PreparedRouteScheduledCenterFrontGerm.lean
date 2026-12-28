import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFront
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterLineJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterScalar
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFiberCurve
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayHeldEquation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySchur
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Physical germs on the fitted line -/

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



variable (j : Fin D.n) (a : Fin L.result.n)

theorem upper_front (early : j.val < extra) :
    ∀ᶠ x in L.result.sourceFilter,
      ambientJet (List.replicate (p-1) (Fin.castAdd k (Fin.last n))) (Y i).value ∘ upperLine (R := R) L a x
        =ᶠ[𝓝 0] L.front j a x := by
  have maps := L.physical_source.tendsto_source (X.strict.comp L.strict)
  filter_upwards [maps.eventually R.readings, L.physical_smooth, L.physical_readings,
    L.pair.uncut.source_inside] with x old smooth read hx
  have near : Tendsto (L.lineAt a x) (𝓝 0) (𝓝 x) := by
    simpa only [lineAt_zero] using (L.lineAt_analytic a x).continuousAt.tendsto
  filter_upwards [near.eventually (smooth.continuousAt.eventually old),
    near.eventually read, near.eventually (L.result.field.core.realDomain_open.mem_nhds hx)]
    with t before now on
  refine (read_front V _ before.original).symm.trans ((before.value V.widthSlot).symm.trans ?_)
  refine now.2.1.trans ?_
  rw [L.front_eq j a R.transverse early, L.transverse_identity _ on, L.width _ on]
  rfl

theorem upper_width (uncut : R.position.before.NoCut)
    {μ : FlagExponent R.position.before.m} (eq : ν = raiseExponent X.node μ)
    (early : j.val < extra) :
    ∀ᶠ x in L.result.sourceFilter,
      (D.field.monomial ν ∘ L.held j a x) =ᶠ[𝓝 0]
        (monomialValue L.result.field L.pair.width ∘ L.lineAt a x) :=
  L.held_width j a uncut R.transverse eq early

theorem upper_constant {x : Space (L.result.n+L.result.k)} :
    upperLine (R := R) L a x 0 = R.paired.project (L.physical x) := by
  exact congrArg (R.paired.project ∘ L.physical) (L.lineAt_zero a x)

#print axioms upper_front
#print axioms upper_width
#print axioms upper_constant

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
