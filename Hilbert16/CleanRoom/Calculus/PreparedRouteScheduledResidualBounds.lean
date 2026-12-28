import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteBalancedFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionWeights
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledResidualDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthScales
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The finite logarithmic cost of the new scale block -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledPromotionReplay

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E : ScheduledPreparedEndpoint source} {r : ℕ} {O : OrdinaryFlag E.F r} {w : ℕ → ℝ}
  {R : ScheduledPromotionReplay E O w} (U : R.Calibrated)

/-- The positive numerical width before imposing the transverse equation. -/
def Calibrated.width : Space (R.result.n + R.result.k) → ℝ :=
  R.result.affineWidth R.actualExponent R.constant U.weights

theorem Calibrated.width_pos (x : Space (R.result.n + R.result.k)) : 0 < U.width x :=
  R.result.affineWidth_pos _ _ _ _

theorem Calibrated.log_partial (x v : Space (R.result.n + R.result.k))
    (hx : x ∈ R.result.field.core.realDomain) :
    fderiv ℝ (Real.log ∘ U.width) x v =
      -(∑ i, R.exponent i * Target.scalePartial R.result.field.core x v (R.scaleIndex i)) -
        ∑ j, U.weights j * v (Fin.castAdd R.result.k j) := by
  rw [width, R.result.affineWidth_log_partial _ _ _ x v hx, actualExponent, raiseExponent,
    exponentCoordinates_ofCoordinates, exponentCoordinates_ofCoordinates, extendScaleCoefficient_sum]

/-- Every new scale is at or below the largest participating scale
of the width, even if its own coefficient in the width is zero.
Source: `05-elimination.tex:120–175`. -/
theorem Calibrated.fresh_bound (uncut : E.NoCut) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in R.result.sourceFilter,
      1 ≤ C * (1 + |Real.log (U.width x)|) ∧
        ∀ i ∉ range R.extension.oldNode, R.result.field.core.realScaleFunction x (R.scaleIndex i) ≤
          C * (1 + |Real.log (U.width x)|) := by
  obtain ⟨first, C, pos, before, bound⟩ :=
    (R.history.noCut uncut).width_scale_bound R.actualExponent R.actualExponent_positive R.constant U.weights
  refine ⟨1 + C, by positivity, ?_⟩
  filter_upwards [bound] with x controls
  have large : 1 ≤ 1 + |Real.log (U.width x)| := le_add_of_nonneg_right (abs_nonneg _)
  have one : 1 ≤ 1 + C := le_add_of_nonneg_right pos.le
  refine ⟨one_le_mul_of_one_le_of_one_le one large, fun i fresh => ?_⟩
  rcases R.residual.scalar with ⟨all, _⟩ | ⟨j, _, unit, ordered, _⟩
  · exact (fresh (all i)).elim
  have start : first ≤ R.scaleIndex j := by
    by_contra! h
    have eq := before _ h
    rw [actualExponent, raiseExponent, exponentCoordinates_ofCoordinates, exponentCoordinates_ofCoordinates,
      extendScaleCoefficient_old] at eq
    rw [eq, abs_zero] at unit
    exact zero_ne_one unit
  exact (controls _ (start.trans (R.scaleIndex.monotone (ordered i fresh).1))).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans large))

private theorem cast_dependence {a b d e : ℕ} {G : FlagSignature a d} {H : FlagSignature b e}
    (scales : a = b) (frees : d = e) (sig : HEq G H) (z v h : Space a)
    (diff : ∀ i, i ∉ range G.freeNode → v i = z i * ((∑ j, G.coefficient i j * v j) + h i)) :
    let idx := Fin.castLEOrderEmb scales.symm.le
    ∀ i, i ∉ range H.freeNode → v (idx i) = z (idx i) *
      ((∑ j, H.coefficient i j * v (idx j)) + h (idx i)) := by
  subst b e
  cases eq_of_heq sig
  exact diff

theorem dependent_partial (R : ScheduledPromotionReplay E O w)
    (x v : Space (R.result.n + R.result.k)) (hx : x ∈ R.result.field.core.realDomain) :
    let Q := R.result.field.core
    let d := Target.scalePartial Q x v
    ∀ i, i ∉ range R.extension.signature.freeNode →
      d (R.scaleIndex i) = Q.realScaleFunction x (R.scaleIndex i) *
        ((∑ j, R.extension.signature.coefficient i j * d (R.scaleIndex j)) +
          Target.backgroundPartial Q x v (R.scaleIndex i)) :=
  cast_dependence R.scale_count R.free_count R.signature _ _ _ (Target.dependent_partial _ hx v)

#print axioms Calibrated.log_partial
#print axioms Calibrated.fresh_bound
#print axioms dependent_partial

end Hilbert16.CleanRoom.Route.ScheduledPromotionReplay
