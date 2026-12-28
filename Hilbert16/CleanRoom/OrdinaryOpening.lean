import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HitLogPullback
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningCorrection
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.OrdinaryProjection
import Hilbert16.CleanRoom.PromotionResponse
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.TrackPrefix
/-! # The transverse width on ordinary variations

Read the position of an ordinary variation on the initial chart.
Its multiplier has a finite limit, either an ordinary base
coordinate or the prescribed sign. The power bound for an old
divisor transfers through the ordered flag to this input.
Source: `05-elimination.tex:233–245,264–317,439–474`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r B : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D W Z U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier W} {time : ℕ → ℕ} {ν : Space J.m}

def currentPower (R : LiftRequest X I L) (g : I.Earlier Z) (i : ℕ) :=
  R.widthPower (I.inputAt Z g (Z.anchors.point i))

def ordinaryInputs (R : LiftRequest X I L) (h : I.Earlier W) (old : J.Earlier U)
    (p : CommonInputs U W R.mode.fresh) (proj : CommonInputs J I 1) (accuracy : ℕ) : Prop :=
  ∀ (Z : Endpoint source) (tail : W.Earlier Z), tail.fixedFree →
    ∀ᶠ i in atTop, dist (proj.project (I.inputAt Z (h.trans tail) (Z.anchors.point i)))
      (J.inputAt U old (p.project (W.inputAt Z tail (Z.anchors.point i)))) ≤
        R.currentPower (h.trans tail) i ^ accuracy

theorem ordinaryInputs.start (p : CommonInputs J W R.mode.fresh) (proj : CommonInputs J I 1)
    (eq : ∀ x, proj.project (I.inputAt W h x) = p.project x)
    (calculus : Packages.FormulaPacketClosure source) (accuracy : ℕ) :
    R.ordinaryInputs h (Or.inl rfl : J.Earlier J) p proj accuracy := by
  intro Z tail _
  obtain ⟨pos, _⟩ := R.regular.vanishes_tracking calculus (h.trans tail).tracks_anchors
    (Eventually.of_forall fun i => (h.trans tail).inside _ (Z.anchors.admissible i))
  filter_upwards [pos] with i hi
  rw [Endpoint.inputAt_trans h tail, Function.comp_apply, eq]
  erw [Endpoint.inputAt_refl (Or.inl rfl : J.Earlier J), id_eq, dist_self]
  exact pow_nonneg (pow_nonneg hi.le _) _

theorem openingEquation.current (equation : R.openingEquation h time)
    (calculus : Packages.FormulaPacketClosure source) (tail : W.Earlier Z) :
    let w := R.currentPower (h.trans tail)
    Tendsto w atTop (𝓝 0) ∧ (∀ᶠ i in atTop, 0 < w i) ∧
    ∃ K : ℝ, ∀ᶠ i in atTop, |I.inputAt Z (h.trans tail) (Z.anchors.point i)
      R.augmented.transverseIndex| ≤ K * w i := by
  intro w
  obtain ⟨pos, decay⟩ := R.regular.vanishes_tracking calculus (h.trans tail).tracks_anchors
    (Eventually.of_forall fun i => (h.trans tail).inside _ (Z.anchors.admissible i))
  have small := decay.pow R.mode.power
  rw [zero_pow R.power_pos.ne'] at small
  have positive : ∀ᶠ i in atTop, 0 < w i := pos.mono fun _ hi => pow_pos hi _
  refine ⟨small, positive, ?_⟩
  rcases equation.factor with ⟨j, thick⟩ | ⟨sign, signed⟩
  · have limit := tendsto_pi_nhds.mp tail.tracks_anchors.2.1 j
    refine ⟨|W.b j| + 1, ?_⟩
    filter_upwards [positive, limit.abs.eventually (gt_mem_nhds (lt_add_one _))] with i hi ht
    have eq := thick _ (tail.inside _ (Z.anchors.admissible i))
    rw [Endpoint.inputAt_trans h tail, Function.comp_apply, eq, abs_mul]
    rw [show R.widthPower (I.inputAt W h (W.inputAt Z tail (Z.anchors.point i))) = w i by
      unfold w currentPower
      rw [Endpoint.inputAt_trans h tail, Function.comp_apply]]
    rw [abs_of_pos hi, mul_comm]
    exact mul_le_mul_of_nonneg_right ht.le hi.le
  · refine ⟨1, ?_⟩
    have step := signed.extend tail
    filter_upwards [positive] with i hi
    rw [step _ (Z.anchors.admissible i), abs_mul,
      show |lateralSign sign| = 1 by cases sign <;> norm_num [lateralSign], mul_one,
      one_mul]
    exact (abs_of_pos hi).le

theorem ordinary_lower (calculus : Packages.FormulaPacketClosure source)
    (same : J.m = I.m) (g : I.Earlier Z)
    (low : ∀ᶠ i in atTop, R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i)) :
    ∀ᶠ i in atTop, R.currentPower g i ^ (B + 2) ≤
      monomialValue I.field (ν ∘ Fin.cast same.symm) (I.inputAt Z g (Z.anchors.point i)) := by
  have zero := R.augmented.2.2.2.1
  refine (zero.trans C.earlier).width_lower_transfer (B := B) g calculus R.regular R.power_pos ?_
  filter_upwards [low] with i hi
  dsimp only
  rw [Endpoint.inputAt_trans zero C.earlier, Function.comp_apply,
    zero.read_monomial same _ _ (C.earlier.inside _ (D.anchors.admissible i))]
  exact hi

#print axioms ordinaryInputs.start
#print axioms openingEquation.current
#print axioms ordinary_lower

end Hilbert16.CleanRoom.LiftRequest
