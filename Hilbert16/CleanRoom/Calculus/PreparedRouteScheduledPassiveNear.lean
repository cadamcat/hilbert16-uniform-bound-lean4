import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Root
/-! # Recovering an independent reference with one prescribed extra coordinate -/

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

variable (p : ScheduledPreparedRetention E D) {ξ : Fin (D.n+D.k)}

theorem scheduled_only_extra (balance : D.n + D.k = E.n + E.k + 1)
    (fresh : ξ ∉ range p.position) : ∀ i, i ∉ range p.position → i = ξ := by
  classical
  have kept : Fintype.card {i // i ∈ range p.position} = E.n + E.k := by
    change Fintype.card (range p.position) = _
    rw [Set.card_range_of_injective p.position_injective, Fintype.card_fin]
  have one : Fintype.card {i // i ∉ range p.position} = 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, kept, balance, Nat.add_sub_cancel_left]
  obtain ⟨j, unique⟩ := Fintype.card_eq_one_iff.mp one
  exact fun i h => congrArg Subtype.val ((unique ⟨i, h⟩).trans (unique ⟨ξ, fresh⟩).symm)

theorem scheduled_dist_of_extra (only : ∀ i, i ∉ range p.position → i = ξ)
    {x y : Space (D.n+D.k)} (agrees : x ξ = y ξ) :
    dist x y ≤ dist (p.project x) (p.project y) := by
  rw [dist_eq_norm, dist_eq_norm, p.project_eq]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  by_cases kept : i ∈ range p.position
  · obtain ⟨j, rfl⟩ := kept
    exact norm_le_pi_norm ((coordinateSelector p.position) x - (coordinateSelector p.position) y) j
  rw [only i kept, Pi.sub_apply, agrees, sub_self, norm_zero]
  exact norm_nonneg _

/-- On the common clock, compare both independent references
in the projected variables and use exact agreement in the last
inserted input. Source: `05-elimination.tex:233–245,387–400,836–849`. -/
theorem scheduled_near_of_extra (only : ∀ i, i ∉ range p.position → i = ξ)
    {x y : ℕ → Space (D.n+D.k)} {s t : ℕ → ℕ} (agrees : ∀ a, y a ξ = x a ξ)
    (near : D.NearSamples s x) (old : E.NearSamples t (p.project ∘ x))
    (desired : E.NearSamples t (p.project ∘ y)) : D.NearSamples s y := by
  refine near.displaced (Metric.tendsto_nhds.mpr ?_) ?_
  · intro ε pos
    filter_upwards [old _ (half_pos pos), desired _ (half_pos pos)] with a h g
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact (scheduled_dist_of_extra p only (agrees a)).trans_lt
      ((dist_triangle _ (E.anchors.point (t a)) _).trans_lt
        ((add_lt_add (mem_ball.mp g.1) ((dist_comm _ _).trans_lt (mem_ball.mp h.1))).trans_eq
          (add_halves ε)))
  · filter_upwards [old 1 one_pos, desired 1 one_pos] with a h g i
    have eq := (g.2 i).trans (h.2 i).symm
    simpa only [Function.comp_apply, ScheduledPreparedRetention.project, Fin.append_right,
      p.originalFree] using eq


#print axioms scheduled_only_extra
#print axioms scheduled_dist_of_extra
#print axioms scheduled_near_of_extra

end Hilbert16.CleanRoom.Route
