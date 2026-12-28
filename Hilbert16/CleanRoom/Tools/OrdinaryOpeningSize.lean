import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningCorrection
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.PromotionDirect
import Hilbert16.CleanRoom.PromotionResponse
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.TrackPrefix
/-! # A common bound for the actual transverse coordinate -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D Q : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

/-- The bound on the transverse multiplier is chosen on the base
of the completed history, uniformly for all later ordinary
variations. -/
theorem openingEquation.uniform_size {h : I.Earlier Q} {time : ℕ → ℕ}
    (opening : R.openingEquation h time)
    (calculus : Packages.FormulaPacketClosure source) (one : R.mode.power=1) :
    ∃ B : ℝ, 0 < B ∧ ∀ (Z : Endpoint source) (tail : Q.Earlier Z),
      ∀ᶠ a in atTop, |I.inputAt Z (h.trans tail) (Z.anchors.point a)
        R.augmented.transverseIndex| ≤
          B * R.width.current I (I.inputAt Z (h.trans tail) (Z.anchors.point a)) := by
  rcases opening.factor with ⟨j,thick⟩ | ⟨sign,signed⟩
  · refine ⟨|Q.b j|+1,by positivity,?_⟩
    intro Z tail
    have limit := tendsto_pi_nhds.mp tail.tracks_anchors.2.1 j
    obtain ⟨_,pos,_⟩ := opening.current calculus tail
    filter_upwards [pos,limit.abs.eventually (gt_mem_nhds (lt_add_one _))] with a hp ht
    have eq := thick _ (tail.inside _ (Z.anchors.admissible a))
    rw [Endpoint.inputAt_trans h tail,Function.comp_apply,eq,abs_mul]
    change 0 < R.width.current I (I.inputAt Z (h.trans tail) (Z.anchors.point a)) ^ R.mode.power at hp
    rw [one,pow_one] at hp
    rw [LiftRequest.widthPower,one,pow_one]
    rw [Endpoint.inputAt_trans h tail,Function.comp_apply] at hp
    rw [abs_of_pos hp,mul_comm]
    exact mul_le_mul_of_nonneg_right ht.le hp.le
  · refine ⟨1,one_pos,?_⟩
    intro Z tail
    obtain ⟨_,pos,_⟩ := opening.current calculus tail
    have step := signed.extend tail
    filter_upwards [pos] with a hp
    rw [step _ (Z.anchors.admissible a),LiftRequest.widthPower,one,pow_one,abs_mul,
      show |lateralSign sign| = 1 by cases sign <;> norm_num [lateralSign],mul_one,one_mul]
    change 0 < R.width.current I (I.inputAt Z (h.trans tail) (Z.anchors.point a)) ^ R.mode.power at hp
    rw [one,pow_one] at hp
    exact (abs_of_pos hp).le

#print axioms openingEquation.uniform_size

end Hilbert16.CleanRoom.LiftRequest
