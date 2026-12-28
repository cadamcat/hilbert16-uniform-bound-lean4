import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.MatchedRoomHistory
import Hilbert16.CleanRoom.Tools.RetestCorrectionFreeRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Tools.RoomSteps
/-! # The room of a chart near its anchors, read on its first chart

Near its anchors a chart contains every point whose free inputs lie in the
free room of its first chart and whose retained free inputs lie in the old
free room: every explicit cut of its history admits the old free room, and
the ordinary domain is open about the ordinary limit.
Source: `04-calculus.tex:1121–1125`, `05-elimination.tex:598–605,654–656`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option backward.isDefEq.respectTransparency false in
/-- A chart whose explicit cuts admit the old free room contains, near its
anchors, every point with free inputs in the free room of its first chart and
retained free inputs in the old free room. -/
theorem Retention.room_near_anchors {E D J : Endpoint source} (p : Retention E D) (first : D.first = J)
    (hk : J.k = D.k)
    (cuts : D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in atTop, ∀ x : Space (D.n+D.k), dist x (D.anchors.point a) < ε →
      (fun j : Fin J.k => D.field.freeInput x (Fin.cast hk j)) ∈ J.field.core.freeDomain →
      p.FreeAdmitted x → x ∈ D.field.core.realDomain := by
  have domain := D.history.chain.initialFreeDomain_heq
  change HEq D.history.chain.initialFreeDomain D.first.field.core.freeDomain at domain
  rw [first] at domain
  have transport {a a' : ℕ} (eq : a'=a) {U : Set (Space a)} {V : Set (Space a')} (h : HEq U V) :
      U = (fun x : Space a => fun j : Fin a' => x (Fin.cast eq j)) ⁻¹' V := by
    subst a'
    obtain rfl := eq_of_heq h
    rfl
  have initialRoom := transport hk domain
  have tube := D.history.chain.tubeKept _ cuts
  obtain ⟨δ, hδ, ball⟩ := Metric.mem_nhds_iff.mp
    (D.field.core.ordinaryDomain_open.mem_nhds D.field.core.ordinary_contains)
  refine ⟨min 1 (δ/2), lt_min one_pos (half_pos hδ), ?_⟩
  filter_upwards [tube D.anchors 1, D.anchors.ordinary_converges.eventually (ball_mem_nhds _ (half_pos hδ))]
    with a access near x dx initial old
  apply (D.field.core.real_domain_product _).mpr
  constructor
  · apply ball
    apply mem_ball.mpr
    have d : dist (packetOrdinaryInput (n := D.n) (k := D.k) x)
        (packetOrdinaryInput (n := D.n) (k := D.k) (D.anchors.point a)) ≤ dist x (D.anchors.point a) :=
      (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist _ _ (Fin.castAdd _ j)
    exact (dist_triangle _ _ _).trans_lt
      ((add_lt_add (d.trans_lt (dx.trans_le (min_le_right _ _))) (mem_ball.mp near)).trans_eq (add_halves δ))
  · refine access (D.field.freeInput x) ?_ ?_ ?_
    · rw [initialRoom]
      exact initial
    · intro i
      have d := dist_le_pi_dist x (D.anchors.point a) (Fin.natAdd D.n i)
      rw [Real.dist_eq] at d
      exact d.trans (dx.trans_le (min_le_left _ _)).le
    · unfold Retention.FreeAdmitted at old
      rw [show E.field.freeInput (p.project x) = D.field.freeInput x ∘ p.free from by
        funext j; simp [Retention.project,RealPacketField.freeInput,Function.comp_apply]] at old
      exact old

#print axioms Retention.room_near_anchors

end Hilbert16.CleanRoom
