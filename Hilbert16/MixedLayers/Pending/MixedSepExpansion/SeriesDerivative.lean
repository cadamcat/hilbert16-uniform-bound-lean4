import Mathlib.Analysis.Calculus.SmoothSeries
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.BlockDerivative
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.ChargeTerms
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.DerivativeReindex
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.JetInvariants
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.TerminalRecipe
/-! # Differentiating a normally convergent separated charge series -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem hasDerivAt_of_translate_zero {f : ℂ → ℂ} {d t : ℂ}
    (h : HasDerivAt (fun s => f (t + s)) d 0) : HasDerivAt f d t := by
  have hh : HasDerivAt (fun s => f (t + s)) d (t - t) := by simpa using h
  have hc := hh.comp (h := fun z : ℂ => z - t) t ((hasDerivAt_id t).sub_const t)
  have heq (z : ℂ) : t + (z - t) = z := by ring
  simpa only [Function.comp_def, heq, mul_one] using hc

theorem chargeFunction_hasDerivAt_of_normal {S : MixedSpec} {R : MixedComplexRecipe S}
    (hR : ClockIndependent R) (hS : SecondClockSupported R)
    (c₀ ν vL vW : ℝ) (vx : MixedCoefficientPoint S)
    (hslope : ∀ p, (R.monomial p).slope = c₀)
    (q : (ℂ × ℂ) × MixedCoefficientPoint S) (r : ℝ) (hr : 0 < r)
    (hL : ∀ t ∈ Metric.ball (0 : ℂ) r,
      (q + t • (((vL : ℂ), (vW : ℂ)), vx)).1.1 ≠ 0)
    (hH : ∀ t ∈ Metric.ball (0 : ℂ) r,
      (q + t • (((vL : ℂ), (vW : ℂ)), vx)).1.2 - (c₀ : ℂ) *
        (q + t • (((vL : ℂ), (vW : ℂ)), vx)).1.1 ≠ 0)
    (hcoef : ∀ p t, t ∈ Metric.ball (0 : ℂ) r → DifferentiableAt ℂ
      (fun x => R.coefficient p x 0 0) (q + t • (((vL : ℂ), (vW : ℂ)), vx)).2)
    (u : ℕ → ℝ) (hu : Summable u)
    (hbound : ∀ p t, t ∈ Metric.ball (0 : ℂ) r →
      ‖chargeTerm (MixedComplexRecipe.derivative (((vL : ℂ), (vW : ℂ)), vx) vL vW R)
        c₀ ν p (q + t • (((vL : ℂ), (vW : ℂ)), vx))‖ ≤ u p)
    (hs : Summable (fun p : ℕ => chargeTerm R c₀ ν p q)) :
    HasDerivAt (fun t : ℂ => mixedSepChargeFunction R c₀ ν
      (q + t • (((vL : ℂ), (vW : ℂ)), vx)))
      (mixedSepChargeFunction
        (MixedComplexRecipe.derivative (((vL : ℂ), (vW : ℂ)), vx) vL vW R) c₀ ν q) 0 := by
  let v : (ℂ × ℂ) × MixedCoefficientPoint S := (((vL : ℂ), (vW : ℂ)), vx)
  let D := MixedComplexRecipe.derivative v vL vW R
  let f : ℕ → ℂ → ℂ := fun p t => chargeTerm R c₀ ν p (q + t • v)
  let df : ℕ → ℂ → ℂ := fun p t => ∑ k : Fin 11, chargeTerm D c₀ ν (11 * p + k) (q + t • v)
  let U := fun p : ℕ => ∑ k : Fin 11, u (11 * p + k)
  have hU : Summable U := summable_eleven_blocks hu
  have hpiece : ∀ p t, t ∈ Metric.ball (0 : ℂ) r → HasDerivAt (f p) (df p t) t := by
    intro p t ht
    apply hasDerivAt_of_translate_zero
    have hh := chargeTerm_hasDerivAt hR hS c₀ ν vL vW vx p (q + t • v)
      (hslope p) (hL t ht) (hH t ht) (hcoef p t ht)
    simpa only [f, df, D, v, add_smul, add_assoc] using hh
  have hdf : ∀ p t, t ∈ Metric.ball (0 : ℂ) r → ‖df p t‖ ≤ U p := by
    intro p t ht
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum (fun k _ => hbound (11 * p + k) t ht)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  have hfs : Summable (fun p => f p 0) := by simpa only [f, zero_smul, add_zero] using hs
  have hd := hasDerivAt_tsum_of_isPreconnected hU Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hpiece hdf h0 hfs h0
  have hds : Summable (fun p => chargeTerm D c₀ ν p q) :=
    hu.of_norm_bounded (fun p => by simpa only [zero_smul, add_zero] using hbound p 0 h0)
  have hsum : (∑' p, df p 0) = mixedSepChargeFunction D c₀ ν q := by
    simpa only [df, zero_smul, add_zero] using
      chargeFunction_derivative_blocks R c₀ ν vL vW vx q hds
  rw [hsum] at hd
  simpa only [f, chargeFunction_eq_tsum] using hd

end Hilbert16.MixedLayers.MixedSepExpansion
