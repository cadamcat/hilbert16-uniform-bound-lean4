import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOutput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPastRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactCenterDriver
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactCenterRank
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactDispatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFloorRank
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPositiveDimension
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebaseFamilies
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRequestRank
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleResponse
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
/-! # The three assertions at fixed ordinary dimension -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts ScheduledEvenCenter.VisibleCall.Past

/-- The induction hypothesis at one ordinary dimension. The
visible chart includes the physical inverse and the denominator
charges. The deferred assertion fixes its terminal history before
any floor is realized and includes the estimates at every prefix.
Source: `05-elimination.tex:618–673,984–1028`. -/
structure ScheduledEliminationAt (source : RootCertificate P A) (N : ℕ) : Prop where
  exactMode : ∀ D : ScheduledPreparedEndpoint source, D.n = N → D.n ≤ n →
    D.chain.Through → D.GraphRecipe → D.NoCut → ScheduledRetestFamily D →
    Nonempty (ExactZeroChart P A)
  visible : ∀ {Tag : Type} {M K d p l : ℕ} {G : FlagSignature M K} {free : Fin k ↪o Fin K}
    {c : Space N} {u : Space 1} {Y : Fin (d+1) → RealPacketField Tag G (N+1) (Fin.append c u)}
    {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
    {i : Fin (d+1)} {C : ScheduledEvenCenter H i p l} (V : C.VisibleCall),
    V.lower.GraphRecipe → V.lower.NoCut → ScheduledRetestFamily V.lower →
    Visible V.width (scheduledSamples V.lower V.slot) →
    Tendsto (scheduledSamples V.lower V.slot) atTop (𝓝 0) → Solved V
  deferred : ∀ {Tag : Type} {M K d p l : ℕ} {G : FlagSignature M K} {free : Fin k ↪o Fin K}
    {c : Space N} {u : Space 1} {Y : Fin (d+1) → RealPacketField Tag G (N+1) (Fin.append c u)}
    {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
    {i : Fin (d+1)} {C : ScheduledEvenCenter H i p l} (V : C.VisibleCall),
    V.lower.GraphRecipe → V.lower.NoCut → ScheduledRetestFamily V.lower →
    FloorNegligible V.width (scheduledSamples V.lower V.slot) →
    Tendsto (scheduledSamples V.lower V.slot) atTop (𝓝 0) → ∃ T₀ : Terminal V, T₀.Deferred

namespace ScheduledEliminationAt

variable (laws : ScheduledPreparedRouteLaws source) (all : ScheduledRebaseFamilies source)
    (zero : ∀ a, P.value (A.point a) = 0)
    {N : ℕ} (prev : ∀ j < N, ScheduledEliminationAt source j)

include laws all zero prev in
set_option maxHeartbeats 1100000 in
theorem exact_at (D : ScheduledPreparedEndpoint source) (size : D.n = N) (count : D.n ≤ n)
    (through : D.chain.Through) (graph : D.GraphRecipe) (ok : D.NoCut)
    (family : ScheduledRetestFamily D) : Nonempty (ExactZeroChart P A) := by
  have ranked (p : ℕ) : ∀ D : ScheduledPreparedEndpoint source, D.n = N → D.n ≤ n →
      D.chain.Through → D.GraphRecipe → D.NoCut → ScheduledRetestFamily D →
      ScheduledLeadingOrder D p → Nonempty (ExactZeroChart P A) := by
    induction p using Nat.strong_induction_on with
    | h r smaller =>
      rintro ⟨Tag, M, K, j, d, G, c, Y, B, free, H⟩ eq le hit recipe good valid order
      change j = N at eq
      cases j with
      | zero => exact H.exact_at_zero_dimension hit zero rfl
      | succ j =>
        change j+1 ≤ n at le
        refine laws.exact_rank_step (H := H) all hit recipe good valid zero le order ?_ ?_ ?_
        · intro C gr uncut fam sees small
          obtain ⟨E, Q, _, out⟩ := (prev j (by omega)).visible C.call gr uncut fam sees small
          exact ⟨E, Q, out⟩
        · intro E lt through graph safe retest
          exact (prev E.n (by omega)).exactMode E rfl (by omega) through graph safe retest
        · intro E same through graph safe retest q lt leading
          exact smaller q lt E (same.trans eq) (same.le.trans le) through graph safe retest leading
  by_cases vanished : (D.slots 0).core.tree.array.IsZero
  · exact ⟨D.chain.exactChart through count vanished⟩
  obtain ⟨r, leading⟩ := ScheduledPreparedFormationOn.leadingOrder laws.formation D through zero vanished
  exact ranked r D size count through graph ok family leading

#print axioms exact_at

end ScheduledEliminationAt

end Hilbert16.CleanRoom.Route
