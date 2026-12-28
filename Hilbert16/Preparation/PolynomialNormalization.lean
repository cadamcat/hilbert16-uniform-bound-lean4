import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
/-!
# Normalization of a polynomial of full vanishing order

A monic polynomial whose analytic vanishing order at the origin equals
its degree is a pure power of the coordinate.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- A monic polynomial with full vanishing order at zero is a coordinate power. -/
theorem monic_eq_X_pow_of_analyticOrder {P : Polynomial ℂ} {d : ℕ}
    (hP : P.Monic) (hd : P.natDegree = d)
    (horder : analyticOrderAt P.eval 0 = (d : ℕ∞)) :
    P = Polynomial.X ^ d := by
  have hpolyOrder : analyticOrderAt P.eval 0 = (P.rootMultiplicity 0 : ℕ∞) := by
    obtain ⟨Q, hPQ, hQ⟩ :=
      P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP.ne_zero 0
    apply (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P 0
      (Set.mem_univ 0)).analyticOrderAt_eq_natCast.mpr
    refine ⟨Q.eval, AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q 0
      (Set.mem_univ 0), ?_, ?_⟩
    · exact fun he => hQ (Polynomial.dvd_iff_isRoot.mpr he)
    · filter_upwards [] with z
      conv_lhs => rw [hPQ]
      simp
  have hroot : P.rootMultiplicity 0 = d := by
    simpa using hpolyOrder.symm.trans horder
  have htrailing : P.natTrailingDegree = P.natDegree := by
    calc
      P.natTrailingDegree = P.rootMultiplicity 0 :=
        Polynomial.rootMultiplicity_eq_natTrailingDegree'.symm
      _ = d := hroot
      _ = P.natDegree := hd.symm
  have heq : P = Polynomial.X ^ P.natDegree :=
    hP.eq_X_pow_iff_natTrailingDegree_eq_natDegree.mpr htrailing
  simpa only [hd] using heq

end Hilbert16.Preparation
