import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayRatios
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleCondition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterScale
/-! # Conditioned center outputs in the two first-order cases -/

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

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
