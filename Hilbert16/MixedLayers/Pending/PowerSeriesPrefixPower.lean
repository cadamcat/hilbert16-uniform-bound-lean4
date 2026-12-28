import Hilbert16.MixedLayers.FastFormalRecurrenceDefs
import Hilbert16.MixedLayers.FastSeries
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Source: `08-mixed.tex:836–870,1084–1110`.

Prove the stronger prefix agreement through q by induction on m. At the successor use pow_succ and PowerSeries.coeff_mul; every antidiagonal index is at most the requested coefficient degree. Rewrite each factor by the induction hypothesis and h. Alternatively use equal truncations through q+1 and PowerSeries.trunc_trunc_pow, if its module is already built.
Constants: pure finite coefficient algebra; only inverse-slope coefficients0 through q are read. -/
theorem coeff_powerSeries_pow_eq_of_prefix {n : ℕ}
    (u v : ℕ → FastSeries n) (q : ℕ) (h : ∀ j, j ≤ q → u j = v j) (m : ℕ) :
    PowerSeries.coeff q ((PowerSeries.mk u) ^ m) =
      PowerSeries.coeff q ((PowerSeries.mk v) ^ m) := by
  have hpow : ∀ m k, k ≤ q →
      PowerSeries.coeff k ((PowerSeries.mk u) ^ m) =
        PowerSeries.coeff k ((PowerSeries.mk v) ^ m) := by
    intro m
    induction m with
    | zero =>
        intro k hk
        simp
    | succ m ih =>
        intro k hk
        rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        simp only [PowerSeries.coeff_mk]
        apply Finset.sum_congr rfl
        intro x hx
        have hx₁ : x.1 ≤ k := Finset.HasAntidiagonal.antidiagonal.fst_le hx
        have hx₂ : x.2 ≤ k := Finset.HasAntidiagonal.antidiagonal.snd_le hx
        rw [ih x.1 (le_trans hx₁ hk), h x.2 (le_trans hx₂ hk)]
  exact hpow m q le_rfl

end Hilbert16.MixedLayers
