import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRequest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterAdvance
/-! # An earlier observation after a fixed extension -/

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

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
