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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactCenterDriver
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactDispatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebaseFamilies
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledRootRecords
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
/-! # Exact elimination from the visible center assertion -/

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

open Hilbert16.EliminationCharts

/-- Only the lower ordinary dimension is queried on the remaining
exact branch. The input is the actual even sum of centered jets.
Source: `05-elimination.tex:623–635,731–759`. -/
def ScheduledVisibleCenters (source : RootCertificate P A) :=
  ∀ {Tag : Type} {M K N d p : ℕ} {G : FlagSignature M K} {free : Fin k ↪o Fin K}
    {c : Space (N+1)} {Y : Fin (d+1) → RealPacketField Tag G (N+1) c}
    {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
    (C : ScheduledExactVisibleCenter H p),
    C.call.lower.GraphRecipe → C.call.lower.NoCut → ScheduledRetestFamily C.call.lower →
    Visible C.call.width (scheduledSamples C.call.lower C.call.slot) →
    Tendsto (scheduledSamples C.call.lower C.call.slot) atTop (𝓝 0) → C.Solved

theorem ScheduledPreparedRouteLaws.exact_of_centers (laws : ScheduledPreparedRouteLaws source)
    (all : ScheduledRebaseFamilies source) (zero : ∀ a, P.value (A.point a) = 0)
    (centers : ScheduledVisibleCenters source) (dimension : ℕ) :
    ∀ D : ScheduledPreparedEndpoint source, D.n = dimension → D.n ≤ n →
      D.chain.Through → D.GraphRecipe → D.NoCut → ScheduledRetestFamily D →
      Nonempty (ExactZeroChart P A) := by
  induction dimension using Nat.strong_induction_on with
  | h dim lower =>
    have ranked (p : ℕ) : ∀ D : ScheduledPreparedEndpoint source, D.n = dim → D.n ≤ n →
        D.chain.Through → D.GraphRecipe → D.NoCut → ScheduledRetestFamily D →
        ScheduledLeadingOrder D p → Nonempty (ExactZeroChart P A) := by
      induction p using Nat.strong_induction_on with
      | h r smaller =>
        rintro ⟨Tag, M, K, N, d, G, c, Y, B, free, H⟩ size count through graph ok family order
        change N = dim at size
        cases N with
        | zero => exact H.exact_at_zero_dimension through zero rfl
        | succ N =>
          change N+1 ≤ n at count
          refine laws.exact_rank_step (H := H) all through graph ok family zero count order
            (fun C => centers C) ?_ ?_
          · intro D le hit recipe safe valid
            exact lower D.n (by omega) D rfl (by omega) hit recipe safe valid
          · intro D eq hit recipe safe valid p hp h
            exact smaller p hp D (eq.trans size) (eq.le.trans count) hit recipe safe valid h
    intro D size count through graph ok family
    by_cases vanished : (D.slots 0).core.tree.array.IsZero
    · exact ⟨D.chain.exactChart through count vanished⟩
    obtain ⟨r, leading⟩ := ScheduledPreparedFormationOn.leadingOrder laws.formation D through zero vanished
    exact ranked r D size count through graph ok family leading

/-- The selected primitive starts the joint argument with empty
history and its original free coordinates.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:618–625`. -/
theorem local_exact_zero_chart_of_scheduled_centers {recipe : RootCertificate.Recipe P A}
    (records : ScheduledRootRecords recipe) (uniform : UniformRootLaws P.core) (positive : P.Positive)
    (zero : ∀ a, P.value (A.point a) = 0) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (laws : ScheduledPreparedRouteLaws (recipe.certificate uniform))
    (centers : ScheduledVisibleCenters (recipe.certificate uniform)) :
    Nonempty (ExactZeroChart P A) := by
  let H := records.start uniform positive record
  exact laws.exact_of_centers (records.families uniform positive laws) zero centers n H.endpoint
    rfl le_rfl (fun _ => rfl) (fun _ h => (List.not_mem_nil h).elim)
    (fun _ h => (List.not_mem_nil h).elim) (records.family_first uniform positive laws record)

#print axioms ScheduledPreparedRouteLaws.exact_of_centers
#print axioms local_exact_zero_chart_of_scheduled_centers

end Hilbert16.CleanRoom.Route
