import OAI.Analysis.PathSelection.AnalyticFactors
import Mathlib.Algebra.Polynomial.Splits
/-!
# Uniqueness of monic polynomial factors

Two monic polynomial factors of the same analytic function agree when their
analytic units are nonvanishing on an open set containing every root of both
polynomials. The units preserve vanishing orders and hence root multiplicities.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- Nonvanishing analytic unit factorizations on a region containing all roots have equal monic factors. -/
theorem monic_eq_of_analytic_unit_factorizations
    {P Q : Polynomial ℂ} {F U V : ℂ → ℂ} {D : Set ℂ}
    (hP : P.Monic) (hQ : Q.Monic) (hD : IsOpen D)
    (hProots : ∀ z, P.IsRoot z → z ∈ D)
    (hQroots : ∀ z, Q.IsRoot z → z ∈ D)
    (hU : AnalyticOnNhd ℂ U D) (hV : AnalyticOnNhd ℂ V D)
    (hUnz : ∀ z ∈ D, U z ≠ 0) (hVnz : ∀ z ∈ D, V z ≠ 0)
    (hfactorP : Set.EqOn F (fun z => P.eval z * U z) D)
    (hfactorQ : Set.EqOn F (fun z => Q.eval z * V z) D) :
    P = Q := by
  classical
  have hmult (z : ℂ) : P.rootMultiplicity z = Q.rootMultiplicity z := by
    by_cases hz : z ∈ D
    · have hprod : (P.eval * U) =ᶠ[𝓝 z] (Q.eval * V) := by
        filter_upwards [hD.mem_nhds hz] with w hw
        exact (hfactorP hw).symm.trans (hfactorQ hw)
      have hPa : AnalyticAt ℂ P.eval z :=
        AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P z (Set.mem_univ z)
      have hQa : AnalyticAt ℂ Q.eval z :=
        AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q z (Set.mem_univ z)
      have horder := analyticOrderAt_congr hprod
      rw [analyticOrderAt_mul hPa (hU z hz), analyticOrderAt_mul hQa (hV z hz),
        (hU z hz).analyticOrderAt_eq_zero.mpr (hUnz z hz),
        (hV z hz).analyticOrderAt_eq_zero.mpr (hVnz z hz), add_zero, add_zero,
        OAI.DegeneratingTrees.analyticOrderAt_polynomial_eval P hP.ne_zero z,
        OAI.DegeneratingTrees.analyticOrderAt_polynomial_eval Q hQ.ne_zero z] at horder
      exact_mod_cast horder
    · rw [Polynomial.rootMultiplicity_eq_zero (fun hp => hz (hProots z hp)),
        Polynomial.rootMultiplicity_eq_zero (fun hq => hz (hQroots z hq))]
  have hroots : P.roots = Q.roots := by
    apply Multiset.ext.mpr
    intro z
    simpa only [Polynomial.count_roots] using hmult z
  rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hP,
    (IsAlgClosed.splits Q).eq_prod_roots_of_monic hQ, hroots]

end Hilbert16.Preparation
