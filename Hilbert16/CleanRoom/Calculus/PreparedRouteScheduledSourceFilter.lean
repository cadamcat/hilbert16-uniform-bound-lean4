import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixBall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegimeBall
/-! # The common ordinary neighborhoods of the selected samples -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  (D : ScheduledPreparedEndpoint source)

/-- The input filter of one finite calculation. Its sets contain
a ball of some fixed radius at each sufficiently late sample, cut
only by the original free positions. Source: `05-elimination.tex:43–58,84–98`. -/
def sourceFilter : Filter (Space (D.n + D.k)) where
  sets := {s | ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, D.sourceBall r a ⊆ s}
  univ_sets := ⟨1, one_pos, Eventually.of_forall fun _ => subset_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨r, hr, tail⟩ h
    exact ⟨r, hr, tail.mono fun _ hr => hr.trans h⟩
  inter_sets := by
    rintro _ _ ⟨r, hr, left⟩ ⟨s, hs, right⟩
    refine ⟨min r s, lt_min hr hs, ?_⟩
    filter_upwards [left, right] with a ha hb x hx
    exact ⟨ha (sourceBall_mono (min_le_left _ _) a hx), hb (sourceBall_mono (min_le_right _ _) a hx)⟩

theorem source_eventually {test : Space (D.n + D.k) → Prop} :
    (∀ᶠ x in D.sourceFilter, test x) ↔
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ x ∈ D.sourceBall r a, test x := Iff.rfl

theorem source_ordinary : Tendsto packetOrdinaryInput D.sourceFilter (𝓝 D.b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  refine D.source_eventually.mpr ⟨ε / 2, half_pos pos, ?_⟩
  filter_upwards [D.anchors.ordinary_converges.eventually (ball_mem_nhds _ (half_pos pos))]
    with a close x hx
  have short : dist (packetOrdinaryInput x) (packetOrdinaryInput (D.anchors.point a)) < ε / 2 :=
    (dist_pi_lt_iff (half_pos pos)).mpr fun j =>
      (dist_le_pi_dist x (D.anchors.point a) (Fin.castAdd D.k j)).trans_lt (mem_ball.mp hx.1)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add short (mem_ball.mp close)).trans_eq (add_halves ε))

variable {D}

theorem NoCut.source_inside (uncut : D.NoCut) :
    ∀ᶠ x in D.sourceFilter, x ∈ D.field.core.realDomain := uncut.sourceBall

theorem NoCut.source_test (uncut : D.NoCut) {test : Space (D.n + D.k) → Prop}
    (all : ∀ B : PacketRegimeWitness D.field.core, ∀ᶠ a in atTop, test (B.point a)) :
    ∀ᶠ x in D.sourceFilter, test x := by
  obtain ⟨r, hr, room⟩ := uncut.regime_ball test all
  exact D.source_eventually.mpr ⟨r, hr, room.mono fun a h x hx => (h x hx).2⟩

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
