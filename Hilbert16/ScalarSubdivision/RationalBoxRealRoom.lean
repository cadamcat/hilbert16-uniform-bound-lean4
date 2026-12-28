import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ActualRationalBoxJets
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.NormalizedRationalBoxJets
import Hilbert16.ScalarSubdivision.RationalAnalytic
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealHolomorphicJets
import Hilbert16.ScalarSubdivision.RealRationalJets
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.UniformBoxRealJets
/-! # Actual rational and box jets on their whole common real state room -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem holomorphic_realPart_analyticOnNhd {F : ℂ → ℂ} {r : ℝ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 r)) :
    AnalyticOnNhd ℝ (fun s : ℝ => (F (s : ℂ)).re) (Ioo (-r) r) := by
  intro s hs
  have hs' : (s : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using abs_lt.mpr hs
  exact (Complex.reCLM.analyticAt _).comp
    (((hF _ hs').restrictScalars).comp (Complex.ofRealCLM.analyticAt _))

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

/-- Equality on the actual open state interval propagates to the entire
common real diameter. The tested state may lie outside the physical
coordinate image. Source: 09-subdivision.tex:367–419. -/
theorem RationalDiskData.normalized_boxRealJet_eq_on_room (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) {x : Space (a + 2)} (hx : x ∈ P.region)
    {s : ℝ} (hs : |s| < 2 * min ρ B.radius) (k : ℕ) :
    boxRealJet B k (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 s =
      (D.normalizedData hN).scale (clockBasePoint P x) *
        iteratedDeriv k (fun t : ℝ => ((D.normalizedData hN).numerator (clockBasePoint P x)).eval t /
          ((D.normalizedData hN).denominator (clockBasePoint P x)).eval t) s := by
  let r := min ρ B.radius
  let N := D.normalizedData hN
  let v := clockBasePoint P x
  let F := B.extension (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
  let G : ℝ → ℝ := fun t => N.scale v * ((N.numerator v).eval t / (N.denominator v).eval t)
  have hrρ : r ≤ ρ := min_le_left _ _
  have hrB : r ≤ B.radius := min_le_right _ _
  have hF : AnalyticOnNhd ℂ F (Metric.ball 0 (2 * r)) :=
    (B.analytic _ _).mono (Metric.ball_subset_ball (by linarith))
  have hNcomplex := (D.normalizedData_analytic hN (D.base_actual x hx)).mono
    (Metric.ball_subset_ball (show 2 * r ≤ 2 * ρ by linarith))
  have hG : AnalyticOnNhd ℝ G (Ioo (-(2 * r)) (2 * r)) := by
    have h := (analyticOnNhd_const (v := N.scale v)).mul
      (holomorphic_realPart_analyticOnNhd hNcomplex)
    convert h using 1
    funext t
    simp only [G, N, v, complexRational_real, Complex.ofReal_re]
  have hactual : |(P.coordinate x).2| < 2 * r := by
    have hstate : |(P.coordinate x).2| < r := lt_min (D.state_small x hx) (B.estimates x hx).1
    have hr : 0 < r := lt_min D.radius_positive B.radius_positive
    linarith
  have hglobal := (holomorphic_realPart_analyticOnNhd hF).eqOn_of_preconnected_of_eventuallyEq hG
    (convex_Ioo _ _).isPreconnected (abs_lt.mp hactual) (N.box_extension_real_near B hx)
  have hnear : (fun t : ℝ => (F (t : ℂ)).re) =ᶠ[𝓝 s] G := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hs)] with t ht
    exact hglobal ht
  have hreal := real_iteratedDeriv_eq_complex_re (B.analytic
    (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1) k s (by linarith)
  change _ = boxRealJet B k (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 s at hreal
  rw [← hreal, hnear.iteratedDeriv_eq k]
  exact iteratedDeriv_const_mul_field _ _

/-- Every complex state jet agrees at every real point of the common
larger room, including all nonphysical real critical-root candidates.
Source: 09-subdivision.tex:403–419. -/
theorem RationalDiskData.normalized_box_jet_eq_on_real_room (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) {x : Space (a + 2)} (hx : x ∈ P.region)
    {s : ℝ} (hs : |s| < 2 * min ρ B.radius) (k : ℕ) :
    iteratedDeriv k (B.extension (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1) (s : ℂ) =
      ((D.normalizedData hN).scale (clockBasePoint P x) : ℂ) *
        iteratedDeriv k (complexRational ((D.normalizedData hN).numerator (clockBasePoint P x))
          ((D.normalizedData hN).denominator (clockBasePoint P x))) (s : ℂ) := by
  have hsB : |s| < 2 * B.radius := hs.trans_le (by nlinarith [min_le_right ρ B.radius])
  have hsρ : |s| < 2 * ρ := hs.trans_le (by nlinarith [min_le_left ρ B.radius])
  have hcast : iteratedDeriv k (B.extension (fun j => x (Fin.castAdd 2 j))
      (P.coordinate x).1) (s : ℂ) =
      (boxRealJet B k (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 s : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using UniformBoxForm.jet_im_eq_zero B hx k hsB
  rw [hcast, D.normalized_boxRealJet_eq_on_room hN B hx hs k, Complex.ofReal_mul,
    complexRational_iteratedDeriv_real _ _ (D.normalizedData_analytic hN (D.base_actual x hx)) hsρ k]

#print axioms holomorphic_realPart_analyticOnNhd
#print axioms RationalDiskData.normalized_boxRealJet_eq_on_room
#print axioms RationalDiskData.normalized_box_jet_eq_on_real_room

end Hilbert16.ScalarSubdivision
