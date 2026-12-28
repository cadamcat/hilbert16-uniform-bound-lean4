import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDirectSlope
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDirect
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFresh
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayRatios
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledResidualBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledResidualDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.PrefixSupport
/-! # The two direct transverse coefficients -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.OneRateLayers

variable {w : Fin (D.d+1)} {ν : FlagExponent D.m} {c : ℝ}

namespace ScheduledThicknessOpening

variable (U : ScheduledThicknessOpening D w ν c)

theorem fresh_direction :
    Fin.castAdd U.retest.result.k U.axis ∉ range U.retest.paired.position := by
  rintro ⟨i, hi⟩
  induction i using Fin.addCases with
  | left i =>
    simp only [ScheduledPreparedRetention.position, Fin.addCases_left] at hi
    exact U.fresh ⟨i, Fin.castAdd_inj.mp hi⟩
  | right i =>
    simp only [ScheduledPreparedRetention.position, Fin.addCases_right, Fin.ext_iff,
      Fin.val_castAdd, Fin.val_natAdd] at hi
    omega

/-- At fixed old inputs the width is independent of the fresh
ordinary parameter. The explicit thickness factor contributes
one unit of the current monomial.
Source: `05-elimination.tex:333–352`. -/
theorem parameter_derivative (uncut : D.NoCut) :
    let E := U.retest.result
    let μ := raiseExponent U.retest.paired.node ν
    ∀ᶠ x in E.sourceFilter,
      fderiv ℝ (ScheduledRatio.amplitude E μ (fun t => c + t U.axis)) x
        (Pi.single (Fin.castAdd E.k U.axis) 1) = E.field.monomial μ x := by
  intro E μ
  have good := U.retest.history.noCut uncut
  have fresh := U.retest.paired.fresh_monomial U.retest.history.1 uncut good U.fresh_direction ν
  have mono := E.affineWidth_analytic μ 0 0
  rw [ScheduledPreparedEndpoint.affineWidth_zero] at mono
  let L : Space (E.n+E.k) →L[ℝ] ℝ := .proj (Fin.castAdd E.k U.axis)
  filter_upwards [fresh, good.source_inside] with x h hx
  have diff := (L.hasFDerivAt.const_add c).mul (mono x hx).differentiableAt.hasFDerivAt
  have eq : fderiv ℝ (ScheduledRatio.amplitude E μ (fun t => c + t U.axis)) x = _ := diff.fderiv
  rw [eq]
  change fderiv ℝ (E.field.monomial μ) x (Pi.single (Fin.castAdd E.k U.axis) 1) = 0 at h
  simp only [add_apply, smul_apply, smul_eq_mul, h,
    L, ContinuousLinearMap.proj_apply, Pi.single_eq_same, mul_zero, zero_add, mul_one]

#print axioms fresh_direction
#print axioms parameter_derivative

end ScheduledThicknessOpening

namespace ScheduledPromotionReplay

variable {l : ℕ} {O : OrdinaryFlag D.F l} {values : ℕ → ℝ}
  {R : ScheduledPromotionReplay D O values} (U : R.Calibrated) {ξ : Fin (R.result.n+R.result.k)}

/-- The direct logarithmic derivative on the retested chart gives
a fixed positive multiple of the strict monomial. The ordinary
exponential factor is evaluated at the same independent inputs.
Source: `05-elimination.tex:354–378`. -/
theorem Calibrated.parameter_derivative (h : R.Replacement ξ)
    (uncut : D.NoCut) (prior : ScheduledRebasedStart R.extension R.result) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in R.result.sourceFilter,
      c * R.result.field.monomial R.actualExponent x ≤
        |fderiv ℝ (ScheduledRatio.amplitude R.result R.actualExponent U.factor) x (Pi.single ξ 1)| := by
  let E := R.result
  let η (z : Space E.n) := Real.exp (-(R.constant + ∑ j, U.weights j * z j))
  have pos : 0 < η E.b := Real.exp_pos _
  have continuous : Continuous η := by unfold η; fun_prop
  have lower := ((continuous.tendsto E.b).comp E.source_ordinary).eventually
    (le_mem_nhds (half_lt_self pos))
  obtain ⟨_, _, slope⟩ := U.direct_slope h uncut prior
  refine ⟨η E.b / 2, half_pos pos, ?_⟩
  filter_upwards [slope, lower, (R.history.noCut uncut).source_inside] with x active large hx
  have diff : DifferentiableAt ℝ U.width x :=
    (E.affineWidth_analytic R.actualExponent R.constant U.weights _ hx).differentiableAt
  have eq : ScheduledRatio.amplitude E R.actualExponent U.factor =
      fun y => lateralSign R.sign * U.width y :=
    ScheduledRatio.promotion_amplitude _ _ _ _ _
  have read : fderiv ℝ U.width x = U.width x • fderiv ℝ (Real.log ∘ U.width) x := by
    have d := diff.hasFDerivAt.log (U.width_pos x).ne'
    rw [show fderiv ℝ (Real.log ∘ U.width) x = _ from d.fderiv,
      smul_smul, mul_inv_cancel₀ (U.width_pos x).ne', one_smul]
  have sign : |lateralSign R.sign| = 1 := by cases R.sign <;> simp [lateralSign]
  have cost : η E.b / 2 * R.result.field.monomial R.actualExponent x ≤ U.width x := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left large (Real.exp_pos _).le
  rw [eq, (diff.hasFDerivAt.const_mul (lateralSign R.sign)).fderiv, read,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    abs_mul, sign, one_mul, abs_mul, abs_of_pos (U.width_pos x)]
  exact cost.trans (le_mul_of_one_le_right (U.width_pos x).le active.1)

#print axioms Calibrated.parameter_derivative

end ScheduledPromotionReplay

end Hilbert16.CleanRoom.Route
