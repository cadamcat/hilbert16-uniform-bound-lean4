import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPositionMaps
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixAnalytic
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixJetBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # A common forward estimate for every chronological prefix -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

variable {order : ℕ} {p : ScheduledPreparedPosition source (E.n+E.k)}

def ControlledAt (p : ScheduledPreparedPosition source (E.n+E.k)) (order : ℕ)
    (K : ℝ) (x : Space (E.n+E.k)) : Prop :=
  p.input x ∈ p.before.field.core.realDomain ∧ AnalyticAt ℝ p.input x ∧
  ∀ j, 1 ≤ j → j ≤ order → ‖iteratedFDeriv ℝ j p.input x‖ ≤ K

theorem ControlledAt.mono {K L : ℝ} {x : Space (E.n+E.k)}
    (bounded : ControlledAt (E := E) p order K x) (le : K ≤ L) :
    ControlledAt (E := E) p order L x :=
  ⟨bounded.1, bounded.2.1, fun j hj h => (bounded.2.2 _ hj h).trans le⟩

private theorem finite_forward (uncut : E.NoCut) (order : ℕ)
    (ps : List (ScheduledPreparedPosition source (E.n+E.k))) (sub : ps ⊆ E.path) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in E.sourceFilter, ∀ p ∈ ps, ControlledAt (E := E) p order K x := by
  induction ps with
  | nil => exact ⟨1, one_pos, Eventually.of_forall fun _ _ h => (List.not_mem_nil h).elim⟩
  | cons p ps ih =>
    have head : p ∈ E.path := sub List.mem_cons_self
    obtain ⟨K, pos, on⟩ := E.chain.position_forward_jets uncut order p head
    obtain ⟨M, _, rest⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    obtain ⟨L, eq, _⟩ := E.chain.suffix_map p head
    refine ⟨max K M, pos.trans_le (le_max_left _ _), ?_⟩
    filter_upwards [uncut.source_inside, on, rest] with x hx h1 h2 q member
    rcases List.mem_cons.mp member with rfl | earlier
    · exact ⟨by rw [← eq]; exact L.admissible _ hx, E.position_analytic head x hx,
        fun j hj le => (h1 j hj le).trans (le_max_left _ _)⟩
    · exact (h2 q earlier).mono (le_max_right _ _)

/-- Finite requests on a graph history have one ordinary source
radius and one constant for every intermediate input, including
the parameters still independent at a regular equation. In
particular the forward power is zero, independent of the number
of terms in a Taylor polynomial.
Source: `05-elimination.tex:403–426,436–477,486–506`. -/
theorem NoCut.common_forward (uncut : E.NoCut) (order : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in E.sourceFilter,
      x ∈ E.field.core.realDomain ∧ ∀ p ∈ E.path, ControlledAt (E := E) p order K x := by
  obtain ⟨K, pos, all⟩ := finite_forward uncut order E.path (fun _ h => h)
  exact ⟨K, pos, uncut.source_inside.and all⟩

#print axioms ControlledAt.mono
#print axioms NoCut.common_forward

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
