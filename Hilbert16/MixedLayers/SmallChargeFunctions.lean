import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.BoundedPowerCoefficient
import Hilbert16.MixedLayers.Pending.FinitePowerCoefficient
import Hilbert16.MixedLayers.Pending.MassFiberMoment
import Hilbert16.MixedLayers.Pending.NormalSeriesFiniteDim
import Hilbert16.MixedLayers.Pending.NormalSeriesPi
import Hilbert16.MixedLayers.Pending.ShiftedFactorial
import Hilbert16.MixedLayers.Pending.SmallDampingAnalytic
import Hilbert16.MixedLayers.Pending.SmallDampingGevrey
import Hilbert16.MixedLayers.Pending.SmallPolynomialAnalytic
import Hilbert16.MixedLayers.Pending.SmallRatioRadiusOne
import Hilbert16.MixedLayers.Pending.SmallSlopeIndex
import Hilbert16.MixedLayers.Pending.SmallSlopeSupport
import Hilbert16.MixedLayers.Pending.SmallZeroChargeSupport
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalConvergence
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.Weighted.Pending.GeometricMoments
/-! # Finite-argument functions for small-damping charges -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Slow-exponential series and finite inverse-ratio polynomials preserve the original coefficients.
Source: `08-mixed.tex:691–705,737–768,1138–1183`. -/
theorem mixedSmallChargeFunctions {S : MixedSpec} (G : MixedTreeCoefficients S) (lamRoom : ℝ)
    (J : MixedSmallCostControl S) (P : MixedSmallDiskControl S) (Z : MixedSmallCoefficientBounds S)
    (N : MixedSmallNormalCoefficients G lamRoom) : MixedSmallChargeFunctions G lamRoom := by
  have hindex := fun ν => mixedSmall_slopeIndex_spec S J.denominator_positive ν
  have hdamp := mixedSmall_dampingSeries_analytic_bound G lamRoom N
    (fun U hU f v hv hv0 hf hb => normalSeries_finiteDimensional_analytic_bound
      (fun d U hU f v hv hv0 hf hb => normalSeries_pi_analytic_bound hU f v hv hv0 hf hb)
      hU f v hv hv0 hf hb)
  have hseries : ∀ ν : ℝ, 0 ≤ ν → ∀ l e,
      AnalyticOnNhd ℂ (mixedSmallDampingSeries S ν l e) (mixedSmallDampingRoom G lamRoom) :=
    fun ν hν l e => (hdamp.2 ν hν l e).1
  have hbound : ∀ ν : ℝ, 0 ≤ ν → ∀ l e y, y ∈ mixedSmallDampingRoom G lamRoom →
      ‖mixedSmallDampingSeries S ν l e y‖ ≤ 2 * ∑' T : OrderedMixedTree S,
        mixedSmallSeparatedMajorant G ν e T :=
    fun ν hν l e => (hdamp.2 ν hν l e).2
  have hmoment : ∀ Q : ℕ, (∑' T : OrderedMixedTree S, mixedMassMomentMajorant G Q T) ≤
      mixedSmallMomentScale G ^ (Q + 1) * (Q.factorial : ℝ) := by
    intro Q
    exact (mass_fiber_moment_summable
      (fun T : OrderedMixedTree S => G.majorant T / (T.eventCount.factorial : ℝ))
      (fun T => T.mass) (fun T => div_nonneg (G.majorant_nonnegative T) (by positivity))
      G.summable G.ratio G.ratio_positive G.ratio_small G.geometric Q).2.trans
      ((geometric_moment_factorial_bound G.ratio G.ratio_positive G.ratio_small).choose_spec.2 Q).2
  have hcoeff : ∀ ν : ℝ, 0 ≤ ν → ∀ l e x, x ∈ mixedSmallCoefficientRoom G lamRoom → ∀ m : ℕ,
      iteratedDeriv m (fun z => mixedSmallDampingSeries S ν l e (z, x)) 0 / (m.factorial : ℂ) =
        mixedTreeSeparatedSum (S := S) 0 ν (mixedSmallSlopeIndex S ν m) l e x := by
    intro ν hν l e x hx m
    exact iteratedDeriv_tsum_pow_of_bounded
      (fun q => mixedTreeSeparatedSum (S := S) 0 ν (mixedSmallSlopeIndex S ν q) l e x)
      (∑' T : OrderedMixedTree S, mixedSmallSeparatedMajorant G ν e T)
      (tsum_nonneg (N.majorant_nonnegative ν e))
      (fun q => N.bounded ν hν (mixedSmallSlopeIndex S ν q) l e x hx) m
  have hpoly : ∀ ν l J y q,
      iteratedDeriv q (fun h => mixedSmallFullPolynomial S ν l J (h, y)) 0 / (q.factorial : ℂ) =
        if q ≤ J then mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν q) y else 0 := by
    intro ν l J y q
    exact iteratedDeriv_finite_pow_sum_zero
      (fun r => mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν r) y) J q
  refine
    { index_injective := fun ν => (hindex ν).1
      supported := ?_
      zero_supported := mixedSmall_zeroCharge_support J
      room_open := hdamp.1
      analytic := hseries
      bounded := hbound
      coefficient := hcoeff
      gevrey := mixedSmall_dampingSeries_gevrey G lamRoom P Z N (mixedSmall_ratioRadius_le_one S)
        hmoment hbound factorial_add_le_factorial_mul_pow
      polynomial_analytic := mixedSmall_fullPolynomial_analytic G lamRoom hseries
      polynomial_coefficient := hpoly
      polynomial_stable := ?_
      joint_coefficient := ?_ }
  · intro ν hν B l e x hx
    obtain ⟨hgrid, hlower⟩ := mixedSmall_separated_slope_support J ν hν B l e x hx
    exact (hindex ν).2 B hgrid hlower
  · intro ν l J J' y q hq hq'
    rw [hpoly, hpoly, if_pos hq, if_pos hq']
  · intro ν hν l J x hx q m
    have hfun : (fun z =>
        iteratedDeriv q (fun h => mixedSmallFullPolynomial S ν l J (h, (z, x))) 0 /
          (q.factorial : ℂ)) =
        (fun z => if q ≤ J then mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν q) (z, x)
          else 0) := by
      funext z
      exact hpoly ν l J (z, x) q
    rw [hfun]
    by_cases hq : q ≤ J
    · simp only [if_pos hq]
      exact hcoeff ν hν l (mixedSmallInverseIndex S ν q) x hx m
    · simp [hq]

end Hilbert16.MixedLayers
