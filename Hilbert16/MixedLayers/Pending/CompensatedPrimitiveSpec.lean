import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastSeries
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators ENNReal NNReal

/-- Source: `08-mixed.tex:825–850,1084–1118`.

Use PowerSeries coefficient extensionality. The zeroth coefficient vanishes by definition. At positive degree m the derivative and multiplication by X multiply the divided coefficient by m; cancel m in Complex, using m>0.
Constants: exact inverse of v*d/dv on positive state degrees; state coefficient0 is discarded. -/
theorem stateCompensatedPrimitive_spec {n : ℕ} (f : StateSeries n) :
    PowerSeries.coeff 0 (stateCompensatedPrimitive f) = 0 ∧
      PowerSeries.X * PowerSeries.derivative (stateCompensatedPrimitive f) =
        f - PowerSeries.C (PowerSeries.coeff 0 f) := by
  constructor
  · simp [stateCompensatedPrimitive]
  · apply PowerSeries.ext
    intro m
    apply MvPowerSeries.ext
    intro d
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst m
      simp [stateCompensatedPrimitive]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      have hk0 : k + 1 ≠ 0 := by omega
      simp only [stateCompensatedPrimitive, PowerSeries.coeff_mk, if_neg hk0]
      rw [← Nat.cast_succ, ← map_natCast (MvPowerSeries.C : ℂ →+* FastSeries n) (k + 1),
        mul_comm (MvPowerSeries.C (1 / (↑(k + 1) : ℂ)) * PowerSeries.coeff (k + 1) f)
          (MvPowerSeries.C (↑(k + 1) : ℂ)),
        MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul]
      simp only [map_sub, PowerSeries.coeff_C, if_neg hk0, sub_zero]
      have hcast : (↑(k + 1) : ℂ) ≠ 0 := by positivity
      field_simp

end Hilbert16.MixedLayers
