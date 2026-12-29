import Hilbert16.Blueprint.Pending.CompleteInterpolationAllScales
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
import Hilbert16.CleanRoom.Calculus.VerticalFreeJets
/-! # The vertical ordinary derivatives of the actual comparison tests -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.FlagContours

/-- On a signed vertical line the ordinary holomorphic derivative has
the same norm as the complex derivative at the identical input. -/
theorem signedOrdinaryPathJet_norm {n M : ℕ} {b : Space n}
    (T : OrdinaryTest n b M) (sign : Bool) (t v : ℝ) (i : Fin n)
    (r : ℕ) (inside : atHeight sign t v ∈ T.domain) :
    ‖realJet r (fun w => T.value (atHeight sign t w) i) v‖ =
      ‖complexPathJet r (fun z => T.value z i) (atHeight sign t v)‖ := by
  let f := fun z => T.value z i
  let a := Complex.I * (lateralSign sign : ℂ)
  have analytic : AnalyticOnNhd ℂ f T.domain := by
    intro z hz
    exact ((ContinuousLinearMap.proj i : ComplexSpace n →L[ℂ] ℂ).analyticAt _).comp
      (T.holomorphic z hz)
  have line (w : ℝ) : atHeight sign t w = (t : ℂ) + (w : ℂ) * a := by
    rw [atHeight_eq, mul_comm (Complex.I * (lateralSign sign : ℂ))]
  have jet := holomorphicLine_realJet T.domain_open analytic v a (t : ℂ) r (line v ▸ inside)
  have normA : ‖a‖ = 1 := by
    simp [a, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_lateralSign]
  simp_rw [line]
  change ‖realJet r (fun w => f ((t : ℂ) + (w : ℂ) * a)) v‖ = _
  rw [jet, norm_mul, norm_pow, normA, one_pow, one_mul]
  simp only [complexPathJet, iteratedDeriv_eq_iterate] <;> rfl

end Hilbert16.CleanRoom
