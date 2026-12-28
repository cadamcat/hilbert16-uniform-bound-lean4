import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- A fast coefficient of a power is the coefficient of the power series power. -/
theorem fastCoefficientPower_eq_cf {S : MixedSpec} (f : MixedFastIndex S → ℂ) (ell : ℕ) (μ : MixedFastIndex S) :
    fastCoefficientPower f ell μ = cf (ser f ^ ell) μ := by
  classical
  let N := additiveFastDegree μ
  let d : Fin (S.left.count + S.right.count) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm μ
  have hd : Finsupp.degree d ≤ N := by
    rw [Finsupp.degree_eq_sum]
    simp [N, additiveFastDegree, d, Finsupp.equivFunOnFinite]
  have hP : finiteFastPolynomial N f = MvPowerSeries.truncTotal (N + 1) (ser f) := by
    ext e
    rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff,
      MvPowerSeries.coeff_truncTotal_eq_ite]
    simp [ser, MvPowerSeries.coeff_apply, Finsupp.degree_eq_sum]
  have hpow : (finiteFastPolynomial N f ^ ell).coeff d =
      MvPowerSeries.coeff d (ser f ^ ell) := by
    rw [hP]
    exact MvPowerSeries.coeff_truncTotal_pow (p := ser f) (n := N + 1) (x := d)
      (m := ell) (Nat.lt_succ_of_le hd)
  simpa [fastCoefficientPower, cf, N, d] using hpow

end Hilbert16.MixedLayers
