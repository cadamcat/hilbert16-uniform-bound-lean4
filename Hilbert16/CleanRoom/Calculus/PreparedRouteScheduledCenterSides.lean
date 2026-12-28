import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFront
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTracks
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySeparation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The physical variations away from the transverse axis -/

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


theorem sides :
    ∀ᶠ x in L.result.sourceFilter,
      let a := R.mark.input (L.pair.input x)
      let b := R.paired.project (L.physical x)
      b ∈ frozenSlice id (fun _ => a) 0 ∧
        ∀ j : Fin (n+1+k), j ≠ Fin.castAdd k (Fin.last n) →
          dist (b j) (a j) ≤ monomialValue L.result.field L.pair.width x ^ target := by
  filter_upwards [L.retained_values R.member] with x h
  have pos : 0 < monomialValue L.result.field L.pair.width x := Real.exp_pos _
  have f (i : Fin k) : R.paired.project (L.physical x) (Fin.natAdd (n+1) i) =
      R.mark.input (L.pair.input x) (Fin.natAdd (n+1) i) := by
    change R.paired.project (L.physical x) _ = R.paired.project (L.central x) _
    erw [ScheduledPreparedRetention.project, Fin.append_right, ScheduledPreparedRetention.project, Fin.append_right]
    exact h.2 _
  dsimp only
  refine ⟨f, ?_⟩
  intro j hj
  induction j using Fin.addCases with
  | right j =>
    erw [f j, dist_self]
    exact (pow_pos pos _).le
  | left j =>
    have ne : j ≠ Fin.last n := fun eq => hj (congrArg (Fin.castAdd k) eq)
    have lt : j.val+1 < n+1 := by
      have := Fin.val_ne_of_ne ne
      simp only [Fin.val_last] at this
      omega
    have le : C.center.ambient.endpoint.n ≤ R.position.before.n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding R.paired.ordinary
    have shift := R.passive.1 j
    change n+1 ≤ R.position.before.n at le
    change (R.paired.ordinary j).val = R.position.before.n - (n+1) + j.val at shift
    change dist (R.paired.project (L.physical x) (Fin.castAdd k j))
      (R.paired.project (L.central x) (Fin.castAdd k j)) ≤ _
    erw [Real.dist_eq, ScheduledPreparedRetention.project, Fin.append_left,
      ScheduledPreparedRetention.project, Fin.append_left]
    exact h.1 _ (by omega)

theorem displacement (tick : X.clock = R.position.index ∘ s)
    (form : ScheduledRatio r) (depth : 1 ≤ target) :
    Tendsto (fun x => R.paired.project (L.physical x) - R.mark.input (L.pair.input x))
      L.result.sourceFilter (𝓝 0) := by
  obtain ⟨M, _, gap⟩ := L.separation R.member R.solved R.transverse tick form depth
  have small := (L.pair.uncut.monomial_zero L.pair.positive).const_mul M
  rw [mul_zero] at small
  refine squeeze_zero_norm' ?_ small
  filter_upwards [gap] with x h
  rw [← dist_eq_norm]
  exact (R.paired.project_dist _ _).trans h

#print axioms sides
#print axioms displacement

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
