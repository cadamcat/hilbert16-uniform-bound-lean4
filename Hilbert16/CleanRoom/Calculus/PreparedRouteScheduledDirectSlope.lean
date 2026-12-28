import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteBalancedFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteResidualUpper
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionWeights
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledResidualBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledResidualDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRowPartials
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthScales
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.DirectChainNumeric
/-! # The direct logarithmic derivative on an ordinary neighborhood -/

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
  {R : ScheduledPromotionReplay E O w} {ξ : Fin (R.result.n + R.result.k)}

/-- Triangular differentiation introduces at most one positive scale
factor per inserted logarithm and a terminal factor of modulus one.
The old scales have zero derivative in this direction.
Source: `05-elimination.tex:103–155`. -/
theorem Replacement.chain_bounds (h : R.Replacement ξ) (uncut : E.NoCut)
    (prior : ScheduledRebasedStart R.extension R.result)
    (M : Space (R.result.n + R.result.k) → ℝ)
    (bound : ∀ᶠ x in R.result.sourceFilter, 1 ≤ M x ∧ ∀ i ∉ range R.extension.oldNode,
      R.result.field.core.realScaleFunction x (R.scaleIndex i) ≤ M x) :
    ∀ᶠ x in R.result.sourceFilter, ∀ i ∉ range R.extension.oldNode,
      let slope := |Target.scalePartial R.result.field.core x (Pi.single ξ 1) (R.scaleIndex i)|
      1 ≤ slope ∧ slope ≤ M x ^ R.extension.scaleCount := by
  let Q := R.result.field.core
  let v : Space (R.result.n + R.result.k) := Pi.single ξ 1
  have good := R.history.noCut uncut
  filter_upwards [good.scales_large, good.source_inside, h.retained uncut, h.last uncut prior,
    R.before_last uncut prior, bound] with x positive hx old last zero control
  let z := Q.realScaleFunction x ∘ R.scaleIndex
  let d := Target.scalePartial Q x v ∘ R.scaleIndex
  let g := Target.backgroundPartial Q x v ∘ R.scaleIndex
  have freshFree (j : Fin R.extension.freeCount)
      (fresh : R.extension.signature.freeNode j ∉ range R.extension.oldNode) :
      |d (R.extension.signature.freeNode j)| = 1 :=
    (congrArg abs (h.free_partial x hx j fresh)).trans abs_one
  have terminal (i : Fin R.extension.scaleCount) (fresh : i ∉ range R.extension.oldNode)
      (dep : i ∉ range R.extension.signature.freeNode)
      (greatest : ∀ j, j ∉ range R.extension.oldNode → j ≤ i) :
      |g i| = 1 := (congrArg abs (last i fresh dep greatest)).trans abs_one
  have lower := R.residual.graph.fresh_partial_lower (z := z) (d := d) (g := g)
    (fun i => positive (R.scaleIndex i)) old (fun j hj => (freshFree j hj).ge)
    (R.dependent_partial x v hx) (fun i hi hd max => (terminal i hi hd max).ge)
    (fun i hi hd later => zero i hi hd later v)
  have upper := prepared_fresh_partial_upper R.residual.graph (z := z) (d := d) (g := g) control.1
    (fun i hi => ⟨zero_le_one.trans (positive _), control.2 i hi⟩) old
    (fun j hj => (freshFree j hj).le) (R.dependent_partial x v hx)
    (fun i hi hd max => (terminal i hi hd max).le) (fun i hi hd later => zero i hi hd later v)
  exact fun i hi => ⟨lower i hi, upper i hi⟩

/-- At every input in the common ordinary neighborhood, the new
direction changes the logarithmic width by at least one and by at
most a fixed power of its current logarithmic size.
Source: `05-elimination.tex:103–155`. -/
theorem Calibrated.direct_slope (U : R.Calibrated) (h : R.Replacement ξ)
    (uncut : E.NoCut) (prior : ScheduledRebasedStart R.extension R.result) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in R.result.sourceFilter,
      let slope := |fderiv ℝ (Real.log ∘ U.width) x (Pi.single ξ 1)|
      1 ≤ slope ∧ slope ≤ C * (1 + |Real.log (U.width x)|) ^ R.extension.scaleCount := by
  obtain ⟨C, pos, bound⟩ := U.fresh_bound uncut
  let M := fun x => C * (1 + |Real.log (U.width x)|)
  have chain := h.chain_bounds uncut prior M bound
  let v : Space (R.result.n + R.result.k) := Pi.single ξ 1
  refine ⟨C ^ R.extension.scaleCount, by positivity, ?_⟩
  filter_upwards [(R.history.noCut uncut).source_inside, h.retained uncut, chain, bound]
    with x hx old fresh control
  let d := Target.scalePartial R.result.field.core x v ∘ R.scaleIndex
  have formula : fderiv ℝ (Real.log ∘ U.width) x v =
      -(∑ i, R.exponent i * d i) - ∑ j, U.weights j * v (Fin.castAdd R.result.k j) :=
    U.log_partial x v hx
  change 1 ≤ |fderiv ℝ (Real.log ∘ U.width) x v| ∧ _
  rw [← mul_pow]
  rcases U.form with ⟨all, j, new, weight⟩ | ⟨someNew, weight⟩
  · have vanish : ∑ i, R.exponent i * d i = 0 := Finset.sum_eq_zero fun i _ =>
      mul_eq_zero_of_right _ (old i (all i))
    have value : |fderiv ℝ (Real.log ∘ U.width) x v| = 1 := by
      rw [formula, vanish, weight, Finset.sum_eq_single j]
      · rw [Pi.single_eq_same, h.ordinary j new]
        simp [v]
      · intro l _ different
        rw [Pi.single_eq_of_ne different, zero_mul]
      · simp
    rw [value]
    exact ⟨le_rfl, one_le_pow₀ control.1⟩
  rcases R.residual.scalar with ⟨all, _⟩ | ⟨i, hi, unit, order, _⟩
  · exact (someNew all).elim
  have single : ∑ j, R.exponent j * d j = R.exponent i * d i := by
    apply Finset.sum_eq_single i
    · intro j _ ne
      by_cases kept : j ∈ range R.extension.oldNode
      · exact mul_eq_zero_of_right _ (old j kept)
      · rw [(order j kept).2 ne, zero_mul]
    · simp
  have value : |fderiv ℝ (Real.log ∘ U.width) x v| = |d i| := by
    rw [formula, single, weight]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, abs_neg, abs_mul, unit, one_mul]
  rw [value]
  exact fresh i hi

#print axioms Replacement.chain_bounds
#print axioms Calibrated.direct_slope

end Hilbert16.CleanRoom.Route.ScheduledPromotionReplay
