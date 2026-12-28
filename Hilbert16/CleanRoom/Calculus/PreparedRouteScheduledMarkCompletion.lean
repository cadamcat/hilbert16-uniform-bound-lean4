import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTrack
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledMarkPassage
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayJoin
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The previous physical map on the completed product -/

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


namespace Passage

variable {D J : ScheduledPreparedEndpoint source} {f : Space (D.n+D.k) → Space (J.n+J.k)}
    {β : Space J.m} {γ : Space D.m}
    {j : ScheduledPreparedPosition source (E.n+E.k)}
    {w : Fin (j.before.d+1)} {extra order target : ℕ} {X : ScheduledTransverseInput j.before D w extra}
    {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}

set_option maxHeartbeats 800000 in
theorem complete (before : Passage V J D f β γ) (M : Mark V J) (paid : M.Paid β)
    (L : ScheduledComparedLift E D j X ν r s order target) (Z : L.result.Correction)
    {ρ : ℕ → ℝ} {a b : ℕ}
    (left : ∀ᶠ l in atTop, ρ l ^ a ≤ monomialValue J.field β (f (L.complete.map (Z.result.anchors.point l))))
    (right : ∀ᶠ l in atTop, ρ l ^ b ≤ monomialValue L.result.field L.pair.width (Z.result.anchors.point l)) :
    ∃ (Q : Mark V Z.result) (δ : Space Z.result.m) (K : ℕ), Q.Paid δ ∧
      (∀ᶠ l in atTop, ρ l ^ K ≤ monomialValue Z.result.field δ (Z.result.anchors.point l)) ∧
      ∀ᶠ x in Z.result.sourceFilter, Q.input =ᶠ[𝓝 x] M.input ∘ f ∘ L.complete.map := by
  obtain ⟨P, kept, germ⟩ := before.marks M paid
  have atSamples := (L.corrected_inputs Z).comp (Z.result.near_self.tendsto_source strictMono_id)
  have old : ∀ᶠ l in atTop, ρ l ^ a ≤ monomialValue D.field γ (L.complete.map (Z.result.anchors.point l)) :=
    (left.and (atSamples.eventually before.factor)).mono fun _ h => h.1.trans_eq h.2.symm
  obtain ⟨δ, K, charge, bound⟩ := L.join_charges Z kept old right
  refine ⟨P.corrected L Z, δ, K, charge, bound, ?_⟩
  filter_upwards [(L.corrected_inputs Z).eventually germ, (Z.uncut L.pair.uncut).source_inside]
    with x h hx
  exact (L.complete.analytic _ hx).continuousAt.eventually h

end Passage

#print axioms Passage.complete

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
