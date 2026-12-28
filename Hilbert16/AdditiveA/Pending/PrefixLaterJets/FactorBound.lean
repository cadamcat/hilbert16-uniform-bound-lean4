import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Bounds of the geometric factors -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The geometric factors are bounded on the ball of radius `3/2` times the ordinary radius.

Proof sketch: each `additiveGeomFactor hmodel X G t` is analytic on `additiveGeomOrdDomain X G =
ball (complexify b) (2 ρ)` (`analyticOnNhd_additiveGeomFactor`, `PrefixShifts.lean:1481`), hence continuous
on the compact `closedBall (complexify b) (3/2 ρ)` (`ρ > 0`: `additiveOrdRadius_pos`), so bounded there
(`IsCompact.exists_bound_of_continuousOn`); take the maximum over the finitely many `t`
(`Finset.sup'` or `Finset.sum` of the bounds) and `max 1`. Source: `06-additive.tex:1211–1252`. -/
theorem additiveGeomFactor_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) :
    ∃ Kf : ℝ, 1 ≤ Kf ∧ ∀ w ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G),
      ∀ t, ‖additiveGeomFactor hmodel X G t w‖ ≤ Kf := by
  have hρ : 0 < additiveOrdRadius X G := additiveOrdRadius_pos X G
  have hsub : Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) ⊆
      additiveGeomOrdDomain X G := by
    intro w hw
    rw [Metric.mem_closedBall] at hw
    unfold additiveGeomOrdDomain
    rw [Metric.mem_ball]
    linarith
  have hbound : ∀ t : Fin (5 + 6 * m), ∃ C : ℝ, ∀ w ∈
      Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G),
        ‖additiveGeomFactor hmodel X G t w‖ ≤ C := fun t =>
    IsCompact.exists_bound_of_continuousOn
      (isCompact_closedBall (complexify b) (3 / 2 * additiveOrdRadius X G))
      ((analyticOnNhd_additiveGeomFactor hmodel X G t).continuousOn.mono hsub)
  choose C hC using hbound
  have hnonneg : 0 ≤ ∑ t, |C t| := Finset.sum_nonneg (fun t _ => abs_nonneg (C t))
  refine ⟨1 + ∑ t, |C t|, by linarith, ?_⟩
  intro w hw t
  have hwc : w ∈ Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) :=
    Metric.ball_subset_closedBall hw
  have h1 : C t ≤ |C t| := le_abs_self _
  have h2 : |C t| ≤ ∑ s, |C s| :=
    Finset.single_le_sum (fun s _ => abs_nonneg (C s)) (Finset.mem_univ t)
  linarith [hC t w hwc]

end Hilbert16.AdditiveA
