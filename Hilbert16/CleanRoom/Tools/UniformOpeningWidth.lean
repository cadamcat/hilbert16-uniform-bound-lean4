import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningCorrection
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.PromotionResponse
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.TrackPrefix
/-! # A uniform transverse bound on ordinary continuations

The opening equation fixes the multiplier as a particular independent
ordinary coordinate or a fixed sign. Its limiting value is determined
by the original chart, so one transverse bound applies to every
subsequent ordinary continuation. Source: `05-elimination.tex:233–245,
345–352,439–493,891–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {h : I.Earlier E} {time : ℕ → ℕ}

/-- The factor in the opening equation is bounded by the same
constant over all actual continuations of the chart. -/
theorem openingEquation.current_uniform (eq : R.openingEquation h time)
    (calculus : Packages.FormulaPacketClosure source) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Z : Endpoint source) (tail : E.Earlier Z),
      let ρ := R.currentPower (h.trans tail)
      Tendsto ρ atTop (𝓝 0) ∧ (∀ᶠ i in atTop, 0 < ρ i) ∧
      ∀ᶠ i in atTop, |I.inputAt Z (h.trans tail) (Z.anchors.point i) R.augmented.transverseIndex| ≤ K*ρ i := by
  rcases eq.factor with ⟨j,thick⟩ | ⟨sign,signed⟩
  · refine ⟨|E.b j|+1,le_add_of_nonneg_left (abs_nonneg _),fun Z tail => ?_⟩
    obtain ⟨lim,pos,_⟩ := eq.current calculus tail
    refine ⟨lim,pos,?_⟩
    have limit := tendsto_pi_nhds.mp tail.tracks_anchors.2.1 j
    filter_upwards [pos,limit.abs.eventually (gt_mem_nhds (lt_add_one _))] with i hi ht
    have read := thick _ (tail.inside _ (Z.anchors.admissible i))
    rw [Endpoint.inputAt_trans h tail,Function.comp_apply,read,abs_mul]
    rw [show R.widthPower (I.inputAt E h (E.inputAt Z tail (Z.anchors.point i))) = R.currentPower (h.trans tail) i by
      unfold currentPower
      rw [Endpoint.inputAt_trans h tail,Function.comp_apply]]
    rw [abs_of_pos hi,mul_comm]
    exact mul_le_mul_of_nonneg_right ht.le hi.le
  · refine ⟨1,le_rfl,fun Z tail => ?_⟩
    obtain ⟨lim,pos,_⟩ := eq.current calculus tail
    refine ⟨lim,pos,?_⟩
    have step := signed.extend tail
    filter_upwards [pos] with i hi
    rw [step _ (Z.anchors.admissible i),abs_mul,show |lateralSign sign| = 1 by cases sign <;> norm_num [lateralSign],mul_one,one_mul]
    exact (abs_of_pos hi).le

#print axioms openingEquation.current_uniform

end Hilbert16.CleanRoom.LiftRequest
