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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterExactStep
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOutput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactDispatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebaseFamilies
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
/-! # The exact induction step from the smaller visible assertion -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space (n+1)} {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) b}
  {B : PacketRegimeWitness (Y 0).core}


variable {H : ScheduledPreparedChain source free Y B} {p : ℕ}

namespace ScheduledExactVisibleCenter

def Solved (C : ScheduledExactVisibleCenter H p) :=
  ∃ (E : ScheduledPreparedEndpoint source) (R : C.call.Past E), Nonempty R.Output

/-- Only the lower visible output enters the remaining exact
step. The fitted equation and its actual corrected input are
constructed after the choice of this output.
Source: `05-elimination.tex:623–626,710–816`. -/
theorem smaller (C : ScheduledExactVisibleCenter H p)
    (laws : ScheduledPreparedRouteLaws source) (all : ScheduledRebaseFamilies source)
    (uncut : H.endpoint.NoCut) (zero : ∀ a, P.value (A.point a) = 0) (solved : C.Solved) :
    ∃ D : ScheduledPreparedEndpoint source, D.chain.Through ∧ D.GraphRecipe ∧ D.NoCut ∧
      ScheduledRetestFamily D ∧ D.n ≤ n+1 ∧
      ((D.slots 0).core.tree.array.IsZero ∨ ∃ r < p, ScheduledLeadingOrder D r) := by
  obtain ⟨E, R, ⟨out⟩⟩ := solved
  exact out.exact_step C.exactData laws all (C.uncut uncut) C.through zero C.high
    (fun _ pos le => Nat.dvd_factorial pos le) (Nat.factorial_pos p)
    C.analytic C.coefficient C.top C.weights C.normalization

end ScheduledExactVisibleCenter

theorem ScheduledPreparedRouteLaws.exact_rank_step (laws : ScheduledPreparedRouteLaws source)
    (all : ScheduledRebaseFamilies source) (through : H.Through) (graph : H.endpoint.GraphRecipe)
    (uncut : H.endpoint.NoCut) (family : ScheduledRetestFamily H.endpoint)
    (zero : ∀ a, P.value (A.point a) = 0) (count : n+1 ≤ n₀) (order : ScheduledLeadingOrder H.endpoint p)
    (visible : ∀ C : ScheduledExactVisibleCenter H p, C.call.lower.GraphRecipe → C.call.lower.NoCut →
      ScheduledRetestFamily C.call.lower → Visible C.call.width (scheduledSamples C.call.lower C.call.slot) →
      Tendsto (scheduledSamples C.call.lower C.call.slot) atTop (𝓝 0) → C.Solved)
    (lower : ∀ D : ScheduledPreparedEndpoint source, D.n ≤ n → D.chain.Through → D.GraphRecipe →
      D.NoCut → ScheduledRetestFamily D → Nonempty (ExactZeroChart P A))
    (rank : ∀ D : ScheduledPreparedEndpoint source, D.n = n+1 → D.chain.Through → D.GraphRecipe →
      D.NoCut → ScheduledRetestFamily D → ∀ r < p, ScheduledLeadingOrder D r →
      Nonempty (ExactZeroChart P A)) :
    Nonempty (ExactZeroChart P A) := by
  rcases laws.exact_exit_or_visible_center H through graph zero count p order with closed | later | pending
  · exact closed
  · obtain ⟨D, size, hit, graph, start, good⟩ := later
    exact lower D size.le hit graph (good uncut) (family.of_initial start)
  obtain ⟨C⟩ := pending
  obtain ⟨_, recipe, start, active, _, small⟩ := C.lower_data
  have solved := visible C recipe (C.call.lower_uncut (C.uncut uncut))
    (family.of_initial start) active small
  obtain ⟨D, hit, valid, safe, retest, size, result⟩ := C.smaller laws all uncut zero solved
  rcases result with vanishes | ⟨r, hr, leading⟩
  · exact ⟨D.chain.exactChart hit (size.trans count) vanishes⟩
  rcases size.eq_or_lt with same | less
  · exact rank D same hit valid safe retest r hr leading
  · exact lower D (Nat.le_of_lt_succ less) hit valid safe retest

#print axioms ScheduledExactVisibleCenter.smaller
#print axioms ScheduledPreparedRouteLaws.exact_rank_step

end Hilbert16.CleanRoom.Route
