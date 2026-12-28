import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterAdvance
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterContinue
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReady
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRequest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalStep
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleExits
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
/-! # An earlier observation after a fixed extension -/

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


namespace Mark

variable {D : ScheduledPreparedEndpoint source} (M : Mark V D)

theorem at_hits {s : ℕ → ℕ} (hs : StrictMono s) (index : D.chain.index = V.ambient.index ∘ s)
    (hit : ∀ a, M.input (D.anchors.point a) = V.line.center (s a)) :
    ∃ Q : V.Past D, Q.clock = s ∧ Q.mark.input = M.input ∧
      Q.position.before.path.length = M.position.before.path.length :=
  ⟨⟨M.position, M.member, M.paired, s, hs, index, hit, M.readings, M.transverse, M.solved,
    M.passive, M.history⟩, rfl, rfl, rfl⟩

end Mark

variable {D : ScheduledPreparedEndpoint source} {q : ℕ} (S : Rows V q) {N J : ℕ}
    {ρ : ℕ → ℝ} {f : Space (D.n+D.k) → Space (E.n+E.k)} {s : ℕ → ℕ}

theorem advance_ready (ready : R.Ready S ρ N)
    (step : ScheduledPhysicalStep D E f s (ρ ∘ s) J) (idx : D.chain.index = E.chain.index ∘ s)
    (M : Mark V D) {γ : Space D.m} {K : ℕ} (cost : M.Paid γ)
    (pay : ∀ᶠ a in atTop, ρ (s a) ^ K ≤ monomialValue D.field γ (D.anchors.point a))
    (eq : M.input = R.mark.input ∘ f) :
    ∃ Q : V.Past D, Q.clock = R.clock ∘ s ∧ Q.mark.input = R.mark.input ∘ f ∧
      Q.Ready S (ρ ∘ s) (J+N) := by
  have clock := idx.trans (congrArg (· ∘ s) R.indices)
  have hits (a : ℕ) : M.input (D.anchors.point a) = V.line.center (R.clock (s a)) := by
    rw [eq, Function.comp_apply, step.point]
    exact R.center _
  obtain ⟨Q, tick, read, len⟩ := M.at_hits (R.strict.comp step.strict) clock hits
  obtain ⟨X, old⟩ := ready.2
  have line := read.trans eq
  have square := R.continue_square S X Q old step (J := 1) (Eventually.of_forall fun _ => (pow_one _).le)
    (Eventually.of_forall fun _ => Filter.EventuallyEq.of_eq line)
  rw [one_mul] at square
  refine ⟨Q, tick, line, ⟨γ, K, ?_, pay⟩, square⟩
  change ChargedSince D (Q.position.before.path.length+1) γ
  rw [len]
  exact cost

#print axioms Mark.at_hits
#print axioms advance_ready

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
