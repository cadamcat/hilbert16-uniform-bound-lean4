import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.MixedLayers.FastLinearEquation
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastNormOps
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.ExpTaylorCoeff
import Hilbert16.MixedLayers.Pending.InvTaylorCoeff
import Hilbert16.MixedLayers.Pending.OperationSeries
import Hilbert16.MixedLayers.Pending.SnormAdd
import Hilbert16.MixedLayers.Pending.SnormOne
/-!
# The reciprocal and the exponential in the weighted norm

The finite analytic operations on coefficient arrays are power series in the
array minus its constant coefficient. For the reciprocal near one and the
exponential near zero the Taylor coefficients have size at most one, so the
operation moves the constant term by at most twice the norm.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

theorem ser_mixedCoefficientAnalytic (f : ℂ → ℂ) (a : (Fin n → ℕ) → ℂ) :
    ser (mixedCoefficientAnalytic f a) =
      scomp (fun j => iteratedDeriv j f (a 0) / (j.factorial : ℂ))
        (ser a - MvPowerSeries.C (a 0)) :=
  ser_ext fun μ => by rw [cf_ser, mixedCoefficientAnalytic_eq_cf]

/-- The reciprocal of a perturbation of one. -/
theorem snorm_analytic_inv_sub_le {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (w : ℝ≥0)
    {a : (Fin n → ℕ) → ℂ} (ha0 : a 0 = 1) (ha : snorm T w (ser a - 1) ≤ 1 / 2) :
    snorm T w (ser (mixedCoefficientAnalytic (fun z => z⁻¹) a) - 1) ≤
      2 * snorm T w (ser a - 1) := by
  rw [ser_mixedCoefficientAnalytic, ha0, map_one]
  have hc0 : MvPowerSeries.C
      ((fun j => iteratedDeriv j (fun z : ℂ => z⁻¹) 1 / (j.factorial : ℂ)) 0) =
        (1 : FastSeries n) := by
    simp
  have h := snorm_scomp_sub_le_two hT w (c := fun j => iteratedDeriv j (fun z : ℂ => z⁻¹) 1 /
    (j.factorial : ℂ)) norm_iteratedDeriv_inv_one_div_le ha
  rwa [hc0] at h

/-- The exponential of a small array without constant coefficient. -/
theorem snorm_analytic_exp_sub_le {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (w : ℝ≥0)
    {a : (Fin n → ℕ) → ℂ} (ha0 : a 0 = 0) (ha : snorm T w (ser a) ≤ 1 / 2) :
    snorm T w (ser (mixedCoefficientAnalytic Complex.exp a) - 1) ≤ 2 * snorm T w (ser a) := by
  rw [ser_mixedCoefficientAnalytic, ha0, map_zero, sub_zero]
  have hc0 : MvPowerSeries.C
      ((fun j => iteratedDeriv j Complex.exp 0 / (j.factorial : ℂ)) 0) =
        (1 : FastSeries n) := by
    simp
  have h := snorm_scomp_sub_le_two hT w (c := fun j => iteratedDeriv j Complex.exp 0 /
    (j.factorial : ℂ)) norm_iteratedDeriv_exp_zero_div_le ha
  rwa [hc0] at h

theorem snorm_le_one_add (T : Set (Fin n → ℕ)) (w : ℝ≥0) (s : FastSeries n) :
    snorm T w s ≤ 1 + snorm T w (s - 1) := by
  calc snorm T w s = snorm T w (1 + (s - 1)) := by rw [add_sub_cancel]
    _ ≤ snorm T w 1 + snorm T w (s - 1) := snorm_add_le T w _ _
    _ ≤ 1 + snorm T w (s - 1) := by gcongr; exact snorm_one_le T w

end Hilbert16.MixedLayers
