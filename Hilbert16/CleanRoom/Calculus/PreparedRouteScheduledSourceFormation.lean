import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Root
/-! # Formation of bounded expressions after evaluation at a prefix -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source} {s : ℕ → ℕ}

theorem SendsBalls.tendsto_source {f : Space (E.n + E.k) → Space (D.n + D.k)}
    (maps : E.SendsBalls D f s) (strict : StrictMono s) :
    Tendsto f E.sourceFilter D.sourceFilter := by
  apply tendsto_def.mpr
  intro t ht
  obtain ⟨r, hr, room⟩ := (D.source_eventually (test := fun x => x ∈ t)).mp ht
  obtain ⟨δ, pos, sends⟩ := maps r hr
  refine (E.source_eventually (test := fun x => f x ∈ t)).mpr ⟨δ, pos, ?_⟩
  filter_upwards [sends, strict.tendsto_atTop.eventually room] with a on check x hx
  exact check _ (on hx)

/-- Restrict a test from the independent neighborhoods to an
ordinary ball at the original reference free values.
Source: `04-calculus.tex:197–205,561–586`, `05-elimination.tex:295–332`. -/
theorem source_frozen {test : Space (D.n + D.k) → Prop} (valid : ∀ᶠ x in D.sourceFilter, test x) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ t ∈ ball D.b r,
      test (Fin.append t (packetFreeInput (D.anchors.point a))) := by
  obtain ⟨ε, pos, room⟩ := D.source_eventually.mp valid
  refine ⟨ε / 2, half_pos pos, ?_⟩
  filter_upwards [room, D.anchors.ordinary_converges.eventually (ball_mem_nhds _ (half_pos pos))]
    with a valid near t close
  have short : dist t (packetOrdinaryInput (D.anchors.point a)) < ε :=
    (dist_triangle t D.b _).trans_lt ((add_lt_add (mem_ball.mp close)
      ((dist_comm _ _).trans_lt (mem_ball.mp near))).trans_eq (add_halves ε))
  apply valid
  refine ⟨mem_ball.mpr ((dist_pi_lt_iff pos).mpr ?_), fun i => Fin.append_right _ _ _⟩
  intro j
  induction j using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    exact (dist_le_pi_dist t (packetOrdinaryInput (D.anchors.point a)) i).trans_lt short
  | right i =>
    rw [Fin.append_right]
    exact (dist_self _).trans_lt pos

theorem bounded_of_source {f : Space (D.n + D.k) → ℝ} {M : ℝ} (pos : 0 < M)
    (bound : ∀ᶠ x in D.sourceFilter, |f x| ≤ M) : BoundedNear D.anchors.point D.b f := by
  obtain ⟨r, hr, room⟩ := source_frozen bound
  exact ⟨r, M, hr, pos, room⟩

theorem bounded_of_tendsto {f : Space (D.n + D.k) → ℝ} {c : ℝ}
    (lim : Tendsto f D.sourceFilter (𝓝 c)) : BoundedNear D.anchors.point D.b f :=
  bounded_of_source (D := D) (show 0 < |c| + 1 by positivity)
    (lim.abs.eventually (ge_mem_nhds (lt_add_one _)))

#print axioms SendsBalls.tendsto_source
#print axioms source_frozen
#print axioms bounded_of_source
#print axioms bounded_of_tendsto

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
