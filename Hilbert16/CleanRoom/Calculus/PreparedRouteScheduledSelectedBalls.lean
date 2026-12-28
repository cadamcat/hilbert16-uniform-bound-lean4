import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixBall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Root
/-! # Aligning the independent inputs after an ordinary change -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source} {s : ℕ → ℕ}

/-- Only the free part of an independent selection needs to be
checked against the old anchors. The selected ordinary coordinates
converge to the prescribed base throughout the source filter.
Source: `05-elimination.tex:233–245,254–269,439–489`. -/
theorem sends_selection (σ : Fin D.n → Fin E.n) (τ : Fin D.k → Fin E.k)
    (base : ∀ i, E.b (σ i) = D.b i) (hs : StrictMono s)
    (free : ∀ r : ℝ, 0 < r → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ a in atTop, ∀ x ∈ E.sourceBall δ a,
      (∀ i, dist (x (Fin.natAdd E.n (τ i))) (D.anchors.point (s a) (Fin.natAdd D.n i)) < r) ∧
      ∀ j, x (Fin.natAdd E.n (τ (D.oldFree j))) =
        D.anchors.point (s a) (Fin.natAdd D.n (D.oldFree j))) :
    E.SendsBalls D (select σ τ) s := by
  intro ε pos
  obtain ⟨δ, hδ, controls⟩ := free ε pos
  obtain ⟨r, hr, ordinary⟩ := E.source_eventually.mp
    (E.source_ordinary.eventually (ball_mem_nhds _ (half_pos pos)))
  refine ⟨min r δ, lt_min hr hδ, ?_⟩
  filter_upwards [controls, ordinary, hs.tendsto_atTop.eventually
    (D.anchors.ordinary_converges.eventually (ball_mem_nhds _ (half_pos pos)))] with a h near sample x hx
  obtain ⟨close, fixed⟩ := h x (sourceBall_mono (min_le_right _ _) a hx)
  have short := near x (sourceBall_mono (min_le_left _ _) a hx)
  refine ⟨mem_ball.mpr ((dist_pi_lt_iff pos).mpr ?_), fun j => (select_free _ _ _ _).trans (fixed j)⟩
  intro l
  induction l using Fin.addCases with
  | left i =>
    have new := (dist_le_pi_dist (packetOrdinaryInput x) E.b (σ i)).trans_lt (mem_ball.mp short)
    rw [base] at new
    have old := (dist_le_pi_dist (packetOrdinaryInput (D.anchors.point (s a))) D.b i).trans_lt (mem_ball.mp sample)
    rw [select_ordinary]
    exact (dist_triangle _ (D.b i) _).trans_lt ((add_lt_add new ((dist_comm _ _).trans_lt old)).trans_eq (add_halves ε))
  | right i =>
    rw [select_free]
    exact close i

#print axioms sends_selection

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
