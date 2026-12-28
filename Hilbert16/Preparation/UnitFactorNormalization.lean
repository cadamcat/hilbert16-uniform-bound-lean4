import Hilbert16.Preparation.PolynomialNormalization
/-!
# Normalization from an analytic unit factorization

Multiplication by a nonvanishing analytic unit preserves vanishing order.
A monic polynomial factor therefore equals a coordinate power when the
factored function has vanishing order equal to the polynomial degree.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- Full vanishing order normalizes the monic factor of an analytic unit factorization. -/
theorem monic_eq_X_pow_of_unit_factorization
    {P : Polynomial ℂ} {F U : ℂ → ℂ} {d : ℕ}
    (hP : P.Monic) (hd : P.natDegree = d)
    (hU : AnalyticAt ℂ U 0) (hU0 : U 0 ≠ 0)
    (hfactor : F =ᶠ[𝓝 (0 : ℂ)] (fun z => P.eval z * U z))
    (horder : analyticOrderAt F 0 = (d : ℕ∞)) :
    P = Polynomial.X ^ d := by
  have hpoly : AnalyticAt ℂ P.eval 0 :=
    AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P 0 (Set.mem_univ 0)
  apply monic_eq_X_pow_of_analyticOrder hP hd
  calc
    analyticOrderAt P.eval 0 = analyticOrderAt (P.eval * U) 0 := by
      rw [analyticOrderAt_mul hpoly hU, hU.analyticOrderAt_eq_zero.mpr hU0, add_zero]
    _ = analyticOrderAt F 0 := (analyticOrderAt_congr hfactor).symm
    _ = (d : ℕ∞) := horder

end Hilbert16.Preparation
