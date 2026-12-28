import Hilbert16.MixedLayers.FastJointNorm
import Hilbert16.MixedLayers.FastJointSeries
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.KnormC
import Hilbert16.MixedLayers.Pending.KnormVcompSub
import Hilbert16.MixedLayers.Pending.SnormAdd
import Hilbert16.MixedLayers.Pending.SnormCMul
import Hilbert16.MixedLayers.Pending.SnormMul
import Hilbert16.MixedLayers.Pending.SnormOne
import Hilbert16.MixedLayers.Pending.SnormSub
import Hilbert16.MixedLayers.Pending.SnormVcomp
import Hilbert16.MixedLayers.Pending.SnormVcompSub
/-!
# Analytic operations in the weighted norms

A scalar power series with coefficients of size at most one, applied to a
series of norm at most one half, moves the constant term by at most twice the
norm. Products of perturbations of one, and substitution of a small fast series
into a joint series, are bounded in the same norms.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {n : ℕ}

theorem snorm_C_le (T : Set (Fin n → ℕ)) (w : ℝ≥0) (a : ℂ) :
    snorm T w (MvPowerSeries.C a : FastSeries n) ≤ ‖a‖₊ := by
  have h := snorm_C_mul T w a (1 : FastSeries n)
  rw [mul_one] at h
  rw [h]
  calc (‖a‖₊ : ℝ≥0∞) * snorm T w 1 ≤ ‖a‖₊ * 1 := by gcongr; exact snorm_one_le T w
    _ = ‖a‖₊ := mul_one _

theorem tsum_pow_succ_le_two {x : ℝ≥0∞} (hx : x ≤ 1 / 2) :
    ∑' m : ℕ, x ^ (m + 1) ≤ 2 * x := by
  have hx1 : x < 1 := hx.trans_lt (by norm_num)
  have h2 : (1 - x)⁻¹ ≤ 2 := by
    have : (1 : ℝ≥0∞) / 2 ≤ 1 - x := by
      rw [ENNReal.le_sub_iff_add_le_right (ne_of_lt (hx.trans_lt (by norm_num)))
        (hx.trans (by norm_num))]
      calc (1 : ℝ≥0∞) / 2 + x ≤ 1 / 2 + 1 / 2 := by gcongr
        _ = 1 := ENNReal.add_halves 1
    calc (1 - x)⁻¹ ≤ ((1 : ℝ≥0∞) / 2)⁻¹ := ENNReal.inv_le_inv.mpr this
      _ = 2 := by simp
  calc ∑' m : ℕ, x ^ (m + 1) = x * ∑' m : ℕ, x ^ m := by
        rw [← ENNReal.tsum_mul_left]; congr 1; funext m; ring
    _ = x * (1 - x)⁻¹ := by rw [ENNReal.tsum_geometric]
    _ ≤ x * 2 := by gcongr
    _ = 2 * x := mul_comm _ _

/-- A power series with coefficients of size at most one, applied to a small
fast series, moves its constant term by at most twice the norm. -/
theorem snorm_scomp_sub_le_two {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (w : ℝ≥0)
    {c : ℕ → ℂ} (hc : ∀ j, ‖c j‖ ≤ 1) {ψ : FastSeries n} (hψ : snorm T w ψ ≤ 1 / 2) :
    snorm T w (scomp c ψ - MvPowerSeries.C (c 0)) ≤ 2 * snorm T w ψ := by
  have h := snorm_vcomp_sub_le hT w (PowerSeries.mk fun j => MvPowerSeries.C (c j)) ψ
  rw [PowerSeries.coeff_mk] at h
  refine h.trans ((ENNReal.tsum_le_tsum fun m => ?_).trans (tsum_pow_succ_le_two hψ))
  rw [PowerSeries.coeff_mk]
  calc snorm T w (MvPowerSeries.C (c (m + 1))) * snorm T w ψ ^ (m + 1)
      ≤ 1 * snorm T w ψ ^ (m + 1) := by
        gcongr
        refine (snorm_C_le T w _).trans ?_
        exact_mod_cast hc (m + 1)
    _ = snorm T w ψ ^ (m + 1) := one_mul _

theorem snorm_scomp_le_two {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (w : ℝ≥0)
    {c : ℕ → ℂ} (hc : ∀ j, ‖c j‖ ≤ 1) {ψ : FastSeries n} (hψ : snorm T w ψ ≤ 1 / 4) :
    snorm T w (scomp c ψ) ≤ 2 := by
  have h := snorm_scomp_sub_le_two hT w hc (hψ.trans (by norm_num))
  have hsplit : scomp c ψ = (scomp c ψ - MvPowerSeries.C (c 0)) + MvPowerSeries.C (c 0) := by
    ring
  rw [hsplit]
  refine (snorm_add_le T w _ _).trans ?_
  have h1 : snorm T w (MvPowerSeries.C (c 0) : FastSeries n) ≤ 1 :=
    (snorm_C_le T w _).trans (by exact_mod_cast hc 0)
  have h2 : 2 * snorm T w ψ ≤ 1 :=
    calc 2 * snorm T w ψ ≤ 2 * (1 / 2) := by gcongr; exact hψ.trans (by norm_num)
      _ = 1 := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
  calc _ ≤ 1 + 1 := add_le_add (h.trans h2) h1
    _ = 2 := one_add_one_eq_two

/-- A perturbation of one times a perturbation of one. -/
theorem snorm_mul_sub_one_le {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (w : ℝ≥0)
    (a b : FastSeries n) :
    snorm T w (a * b - 1) ≤
      snorm T w (a - 1) * snorm T w (b - 1) + snorm T w (a - 1) + snorm T w (b - 1) := by
  have hid : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by ring
  rw [hid]
  refine (snorm_add_le T w _ _).trans (add_le_add ((snorm_add_le T w _ _).trans
    (add_le_add (snorm_mul_le hT w _ _) le_rfl)) le_rfl)

/-- A joint power series with coefficients of size at most one, applied to a
small joint series, moves its constant term by at most twice the norm. -/
theorem knorm_scomp_sub_le_two {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (w r : ℝ≥0)
    {c : ℕ → ℂ} (hc : ∀ j, ‖c j‖ ≤ 1) {s : FastSeries (n + 1)} (hs : knorm T w r s ≤ 1 / 2) :
    knorm T w r (scomp c s - MvPowerSeries.C (c 0)) ≤ 2 * knorm T w r s := by
  have h := knorm_vcomp_sub_le hT w r (PowerSeries.mk fun j => MvPowerSeries.C (c j)) s
  rw [PowerSeries.coeff_mk] at h
  refine h.trans ((ENNReal.tsum_le_tsum fun m => ?_).trans (tsum_pow_succ_le_two hs))
  rw [PowerSeries.coeff_mk]
  calc knorm T w r (MvPowerSeries.C (c (m + 1))) * knorm T w r s ^ (m + 1)
      ≤ 1 * knorm T w r s ^ (m + 1) := by
        gcongr
        refine (knorm_C_le T w r _).trans ?_
        exact_mod_cast hc (m + 1)
    _ = knorm T w r s ^ (m + 1) := one_mul _

/-- Substituting a fast series of norm at most `r` into the state of a joint
series is bounded by the joint norm with state weight `r`. -/
theorem snorm_vcomp_toState_le {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) {w r : ℝ≥0}
    (s : FastSeries (n + 1)) {φ : FastSeries n} (hφ : snorm T w φ ≤ r) :
    snorm T w (vcomp (toState s) φ) ≤ knorm T w r s := by
  refine (snorm_vcomp_le hT w (toState s) φ).trans (ENNReal.tsum_le_tsum fun m => ?_)
  rw [coeff_toState]
  gcongr

end Hilbert16.MixedLayers
