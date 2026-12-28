import Mathlib.Analysis.Analytic.IsolatedZeros
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockRationalBoxJets
import Hilbert16.ScalarSubdivision.CriticalBranchExtensions
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.RationalAnalytic
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RawRationalBoxJets
import Hilbert16.ScalarSubdivision.UniformBoxRealJets
/-! # Equality of actual rational and box fields on complex state rooms -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

theorem holomorphic_eq_on_real_diameter {F G : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 R))
    (hG : AnalyticOnNhd ℂ G (Metric.ball 0 R))
    (hreal : ∀ s : ℝ, |s| < R → F (s : ℂ) = G (s : ℂ)) :
    Set.EqOn F G (Metric.ball 0 R) := by
  apply hF.eqOn_of_preconnected_of_mem_closure hG (convex_ball (0 : ℂ) R).isPreconnected
    (Metric.mem_ball_self hR)
  rw [Metric.mem_closure_iff]
  intro ε hε
  let s := min R ε / 2
  have hs : 0 < s := half_pos (lt_min hR hε)
  have hsR : s < R := by have := min_le_left R ε; dsimp only [s]; linarith
  have hsε : s < ε := by have := min_le_right R ε; dsimp only [s]; linarith
  refine ⟨(s : ℂ), ⟨hreal s (by rwa [abs_of_pos hs]), ?_⟩, ?_⟩
  · simpa only [Set.mem_singleton_iff, Complex.ofReal_eq_zero] using ne_of_gt hs
  · simpa only [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] using hsε

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

/-- The actual rational and box extensions agree on the entire common
complex disk, including nonphysical candidate centers and circles around
them. Source: 09-subdivision.tex:403–419,433–465,470–477. -/
theorem RationalDiskData.box_extension_eq_on_complex_room (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) {v : Space (a + 1)} (hv : v ∈ scalarClockDomain P) :
    Set.EqOn (B.extension (Fin.init v) (v (Fin.last a)))
      (complexRational (R.numerator v) (R.denominator v))
      (Metric.ball 0 (2 * min ρ B.radius)) := by
  have hr : 0 < 2 * min ρ B.radius := by
    have := lt_min D.radius_positive B.radius_positive
    linarith
  have hF := (B.analytic (Fin.init v) (v (Fin.last a))).mono
    (Metric.ball_subset_ball (show 2 * min ρ B.radius ≤ 2 * B.radius by
      linarith [min_le_right ρ B.radius]))
  have hG : AnalyticOnNhd ℂ (complexRational (R.numerator v) (R.denominator v))
      (Metric.ball 0 (2 * min ρ B.radius)) :=
    complexRational_analyticOnNhd _ _ _ (fun z hz =>
      D.denominator_regular v (D.clockDomain_subset_base hv) z
        ((Metric.ball_subset_ball (show 2 * min ρ B.radius ≤ 2 * ρ by
          linarith [min_le_left ρ B.radius])) hz))
  apply holomorphic_eq_on_real_diameter hr hF hG
  intro s hs
  rw [complexRational_real]
  apply Complex.ext
  · simpa only [boxRealJet, iteratedDeriv_zero, Complex.ofReal_re] using
      D.boxRealJet_eq_raw_on_clockDomain hN B hv hs 0
  · simpa only [iteratedDeriv_zero, Complex.ofReal_im] using
      UniformBoxForm.jet_im_zero_onClockDomain B hv 0
        (hs.trans_le (by linarith [min_le_right ρ B.radius]))

#print axioms holomorphic_eq_on_real_diameter
#print axioms RationalDiskData.box_extension_eq_on_complex_room

end Hilbert16.ScalarSubdivision
