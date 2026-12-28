import Hilbert16.MixedLayers.FastSeries
/-!
# Leibniz rule of a diagonal derivation
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Coefficientwise (`MvPowerSeries.ext`, `coeff_mul`): at `d`, the left side is
`w d * ∑_{(p, q) ∈ antidiagonal d} s_p t_q`; write `w d = w p + w q` for each pair
(`hw (⇑p) (⇑q)` with `⇑(p + q) = ⇑p + ⇑q`, `Finsupp.coe_add`, `Finset.mem_antidiagonal`) and
split the sum (`Finset.sum_add_distrib`, `Finset.mul_sum`). -/
/-- A diagonal derivation of an additive weight is a derivation. -/
theorem wderiv_mul {n : ℕ} {w : (Fin n → ℕ) → ℂ} (hw : IsAddWeight w) (s t : FastSeries n) :
    wderiv w (s * t) = wderiv w s * t + s * wderiv w t := by
  classical
  apply MvPowerSeries.ext
  intro d
  change w (Finsupp.equivFunOnFinite d) * MvPowerSeries.coeff d (s * t) =
    MvPowerSeries.coeff d (wderiv w s * t) + MvPowerSeries.coeff d (s * wderiv w t)
  simp only [MvPowerSeries.coeff_mul]
  simp only [wderiv, MvPowerSeries.coeff_apply]
  let μ := Finsupp.equivFunOnFinite d
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  have hpq : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hidx : Finsupp.equivFunOnFinite x.1 + Finsupp.equivFunOnFinite x.2 = μ := by
    dsimp [μ, Finsupp.equivFunOnFinite]
    simpa only [Finsupp.coe_add] using
      congrArg (fun z : (Fin n →₀ ℕ) => (z : Fin n → ℕ)) hpq
  have hweight : w μ = w (Finsupp.equivFunOnFinite x.1) +
      w (Finsupp.equivFunOnFinite x.2) := by
    rw [← hidx]
    exact hw _ _
  rw [hweight]
  change (w (Finsupp.equivFunOnFinite x.1) + w (Finsupp.equivFunOnFinite x.2)) *
      (s x.1 * t x.2) =
    w (Finsupp.equivFunOnFinite x.1) * s x.1 * t x.2 +
      s x.1 * (w (Finsupp.equivFunOnFinite x.2) * t x.2)
  ring

end Hilbert16.MixedLayers
