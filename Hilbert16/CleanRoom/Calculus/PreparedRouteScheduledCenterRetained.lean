import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDiscrepancy
/-! # The old record values on the transverse reference line -/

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

theorem target_retains (a : ℕ) (j : Fin (R.position.before.n+R.position.before.k))
    (ok : retainedRow R.position j) :
    R.target a j = R.position.input (E.anchors.point a) j := by
  apply R.paired.line_fixed
  intro eq
  erw [ScheduledPreparedRetention.position, Fin.addCases_left] at eq
  have lt := ok _ eq
  have shift := R.passive.1 (Fin.last n)
  change (R.paired.ordinary (Fin.last n)).val = R.position.before.n - (n+1) + n at shift
  omega

variable {R} {D : ScheduledPreparedEndpoint source} {extra order target : ℕ}
  {X : ScheduledTransverseInput R.position.before D (R.paired.slot V.widthSlot) extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (L : ScheduledComparedLift E D R.position X ν r s order target)

/-- The input before the center solve and the new reference agree
in every retained row, even when an earlier record is now free.
Source: `05-elimination.tex:233–245,387–400,750–767`. -/
theorem reference_exact
    (sample : ∀ a, X.input (L.reference a) = R.target (L.pair.clock a))
    (a : ℕ) : L.ReferenceError a 0 := by
  intro j ok
  have agree : X.input (L.reference a) j = L.reference a (row X j) := by
    induction j using Fin.addCases with
    | left h =>
      rw [row, selectIndex, Fin.addCases_left]
      exact X.ordinary _ (D.anchors.admissible _) h _ (ok h rfl) rfl
    | right h =>
      rw [row, selectIndex, Fin.addCases_right]
      exact X.free_input _ (D.anchors.admissible _) h
  rw [← agree, sample, R.target_retains _ _ ok, sub_self, abs_zero]

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
