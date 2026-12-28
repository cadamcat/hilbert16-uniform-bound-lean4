import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockDerivatives
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.ScalarCoordinateDomains
import Hilbert16.ScalarSubdivision.ScalarJetBounds
import Hilbert16.ScalarSubdivision.UniformBoxRealJets
/-! # The actual holomorphic field translated along critical branches -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

theorem UniformBoxForm.extension_bound_onClockDomain (B : UniformBoxForm P)
    {q : Space (a + 1)} (hq : q ∈ scalarClockDomain P) :
    ∀ z ∈ Metric.ball (0 : ℂ) (2 * B.radius),
      ‖B.extension (Fin.init q) (q (Fin.last a)) z‖ ≤
        B.constant * B.scale (Fin.init q) (q (Fin.last a)) := by
  obtain ⟨t, x, hx, heq⟩ := hq
  have hp := congrArg (fun y : Space (a + 2) => Fin.init (Fin.init y)) heq
  have hτ := congrArg (fun y : Space (a + 2) => (Fin.init y) (Fin.last a)) heq
  simp only [scalarCoordinateTuple_eq_snoc, Fin.init_snoc, Fin.snoc_last] at hp hτ
  simpa only [hp, hτ] using (B.estimates x hx).2.1

theorem UniformBoxForm.jet_im_zero_onClockDomain (B : UniformBoxForm P)
    {q : Space (a + 1)} (hq : q ∈ scalarClockDomain P) (k : ℕ)
    {t : ℝ} (ht : |t| < 2 * B.radius) :
    (iteratedDeriv k (B.extension (Fin.init q) (q (Fin.last a))) (t : ℂ)).im = 0 := by
  obtain ⟨u, x, hx, heq⟩ := hq
  have hp := congrArg (fun y : Space (a + 2) => Fin.init (Fin.init y)) heq
  have hτ := congrArg (fun y : Space (a + 2) => (Fin.init y) (Fin.last a)) heq
  simp only [scalarCoordinateTuple_eq_snoc, Fin.init_snoc, Fin.snoc_last] at hp hτ
  simpa only [hp, hτ] using UniformBoxForm.jet_im_eq_zero B hx k ht

namespace RegularCriticalBranch

variable {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

theorem center_bound (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) : |C.center.center q| < B.radius :=
  C.center_room q hq

theorem jet_complex (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) (k : ℕ) :
    iteratedDeriv k (B.extension (Fin.init q) (q (Fin.last a))) (C.center.center q : ℂ) =
      (C.jet k q : ℂ) := by
  apply Complex.ext
  · exact (C.jet_eq_extension hq k).symm
  · exact UniformBoxForm.jet_im_zero_onClockDomain B (C.base_mem_clockDomain hq) k
      (by linarith [C.center_bound hq, B.radius_positive])

def shiftedExtension (C : RegularCriticalBranch P B n θ) (q : Space (a + 1)) (r : ℂ) : ℂ :=
  B.extension (Fin.init q) (q (Fin.last a)) ((C.center.center q : ℂ) + r)

/-- The full drift includes the derivative of the moving center.
Source: 09-subdivision.tex:411–419. -/
def translatedExtension (C : RegularCriticalBranch P B n θ)
    (q : Space (a + 1)) (r : ℂ) : ℂ :=
  C.shiftedExtension q r - (q (Fin.last a) * clockDerivative C.center.center q : ℝ)

theorem shiftedExtension_room (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base)
    {r : ℂ} (hr : r ∈ Metric.ball (0 : ℂ) B.radius) :
    (C.center.center q : ℂ) + r ∈ Metric.ball (0 : ℂ) (2 * B.radius) := by
  rw [Metric.mem_ball, dist_zero_right] at hr ⊢
  have hc : ‖(C.center.center q : ℂ)‖ < B.radius := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using C.center_bound hq
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem shiftedExtension_analytic (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) :
    AnalyticOnNhd ℂ (C.shiftedExtension q) (Metric.ball 0 B.radius) := by
  intro r hr
  exact (B.analytic _ _ _ (C.shiftedExtension_room hq hr)).comp
    (analyticAt_const.add analyticAt_id)

theorem translatedExtension_analytic (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) :
    AnalyticOnNhd ℂ (C.translatedExtension q) (Metric.ball 0 B.radius) := by
  intro r hr
  exact (C.shiftedExtension_analytic hq r hr).sub analyticAt_const

theorem shiftedExtension_jet (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) (k : ℕ) :
    iteratedDeriv k (C.shiftedExtension q) 0 = (C.jet k q : ℂ) := by
  unfold shiftedExtension
  simpa only [iteratedDeriv_comp_const_add, add_zero] using C.jet_complex hq k

/-- The normalized scale bounds the translated field before the drift is
subtracted; no center-derivative bound is required.
Source: 09-subdivision.tex:411–419,461–465. -/
theorem shiftedExtension_bound (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) :
    ∀ r ∈ Metric.ball (0 : ℂ) B.radius, ‖C.shiftedExtension q r‖ ≤
      (B.constant * boxJetSumConstant B) *
        scalarBoxScale P B (Fin.init q) (q (Fin.last a)) := by
  intro r hr
  exact UniformBoxForm.extension_bound_onClockDomain (definablyScaledBox P B)
    (C.base_mem_clockDomain hq) _ (C.shiftedExtension_room hq hr)

end RegularCriticalBranch

#print axioms UniformBoxForm.extension_bound_onClockDomain
#print axioms UniformBoxForm.jet_im_zero_onClockDomain
#print axioms RegularCriticalBranch.jet_complex
#print axioms RegularCriticalBranch.shiftedExtension_analytic
#print axioms RegularCriticalBranch.translatedExtension_analytic
#print axioms RegularCriticalBranch.shiftedExtension_jet
#print axioms RegularCriticalBranch.shiftedExtension_bound

end Hilbert16.ScalarSubdivision
