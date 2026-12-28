import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.CancelDivisor
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargedCalculation
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrectionBound
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FormulaStep
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.OrdinaryProjection
import Hilbert16.CleanRoom.OrdinaryReciprocal
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.RelativeScalar
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.WidthLowerOrder
import Hilbert16.Retest.PrefixSupport
/-! # A relative estimate from the replayed inverse product

Multiply the absolute error of the reciprocal by its
nonnegative-order denominator. At the ordinary arguments
this factor is eventually at most one. On the independent
balls its finite derivatives are bounded.
Source: `05-elimination.tex:283–317,439–493,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw B loss : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {hk : I.k = E.k} {time : ℕ → ℕ} {p : CommonInputs U E R.mode.fresh}
  {G : E.Expression} {f : Space (U.n + U.k) → ℝ} {ν : Space E.m}

theorem ordinaryRelative.cancel (h : I.Earlier E)
    (test : Correction E (some G)) (nn : 0 ≤ exponentOfCoordinates E.m ν)
    (compare : R.OrdinaryComparison p accuracy f (E.history.value (G.mul (.monomial (-ν))))) :
    R.ordinaryRelative h p accuracy f (-ν) G := by
  obtain ⟨_, r, K, hr, hK, near⟩ := compare
  have limits : ∃ s : ℝ, 0 < s ∧ ∀ᶠ i in atTop, ∀ x, dist (E.field.ordinaryInput x) E.b < s →
      E.field.freeInput x = E.field.freeInput (E.anchors.point i) →
      1 / 2 ≤ E.history.value G x ∧ E.history.value G x ≤ 2 ∧ monomialValue E.field ν x ≤ 1 := by
    apply E.ordinary_of_suffix
    intro W tail _
    obtain ⟨hm, scales⟩ := tail.scale_positions
    have one := test.one_on_suffix tail
    filter_upwards [one.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      one.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      Factors.exponential_le_one_at W.anchors.flag hm scales nn] with i hl hh low
    exact ⟨hl, hh, low⟩
  obtain ⟨s, hs, small⟩ := limits
  refine ⟨min r s, 1 / 2, max K 2, lt_min hr hs, by norm_num, hK.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [small, near] with i hi hn x hx fixed
  obtain ⟨low, high, le⟩ := hi x (hx.trans_le (min_le_right _ _)) fixed
  obtain ⟨here, there, inside, pos, bound⟩ := hn x (hx.trans_le (min_le_left _ _)) fixed
  refine ⟨here, there, inside, pos, low.trans (le_abs_self _), ?_, ?_⟩
  · rw [abs_of_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) low)]
    exact high.trans (le_max_right _ _)
  let d := monomialValue E.field ν x
  have hd : 0 < d := Real.exp_pos _
  let w := R.widthPower (I.inputAt E h x)
  change ‖E.history.value G x * E.history.value (.monomial (-ν)) x - f (p.project x)‖ ≤
    K * w ^ accuracy at bound
  rw [monomialValue_neg, Real.norm_eq_abs] at bound
  rw [monomialValue_neg, div_inv_eq_mul]
  have equality : E.history.value G x - f (p.project x) * d =
      (E.history.value G x * d⁻¹ - f (p.project x)) * d := by
    rw [sub_mul, mul_assoc, inv_mul_cancel₀ hd.ne', mul_one]
  rw [equality, abs_mul, abs_of_pos hd]
  exact ((mul_le_of_le_one_right (abs_nonneg _) le).trans bound).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg pos.le _))

set_option maxHeartbeats 1900000 in
theorem corrects_of_inverse (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (inputs : R.testInputs h hk p pw)
    (test : Correction E (some G)) (nn : 0 ≤ exponentOfCoordinates E.m ν)
    {γ : Space U.m} (same : HEq (-ν) γ)
    (both : R.bothEstimates h hk p pw B order (accuracy + 1) loss
      (U.history.value (.monomial γ)) (E.history.value (G.mul (.monomial (-ν)))))
    (V : Segment X I Z) (valid : R.continuation V E pw) :
    R.corrects V R.ambientReferenceTransverse pw order accuracy p γ (-ν) G := by
  obtain ⟨⟨_, ordered⟩, tail, W, dim, init, start, stable⟩ := valid
  have ordinary := ordinaryRelative.cancel h test nn (both.values calculus equation inputs)
  obtain ⟨power, _, lim, units, room, target, _⟩ := inputs
  have close := NearIn.cancel_divisor (g := U.history.value (.monomial γ) ∘ p.project)
    (f := G) calculus ν nn lim units room (both.1.1.of_le le_rfl (Nat.le_succ _) units)
  have bound : RoomIn E.anchors.point (R.ambientReferenceTransverse ∘ I.indexAt E h) pw
      (frozenSlice (fun j => Fin.cast hk (R.retention.free j)) E.anchors.point)
      {x | 1 / 2 ≤ |E.history.value G x|} := by
    obtain ⟨c, hc, good⟩ := test.room_bound power lim units room
    exact ⟨c, hc, good.mono fun _ hi x hx => (hi x hx).1.trans (le_abs_self _)⟩
  have pos := units.mono fun _ h => h.1.le
  refine ⟨same, test, relative_of_comparison init stable start tail hk ordinary
    (by norm_num : (0 : ℝ) < 1 / 2) ?_ ?_ pos⟩
  · rw [ordered.1]
    exact (room.inter target pos).inter bound pos
  · rw [ordered.1]
    exact close

#print axioms ordinaryRelative.cancel
#print axioms corrects_of_inverse

end Hilbert16.CleanRoom.LiftRequest
