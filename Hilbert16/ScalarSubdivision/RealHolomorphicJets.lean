import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
/-! # Real restrictions of holomorphic state jets -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Filter
open scoped Topology

/-- Reality on any open real subinterval propagates along the entire real
diameter of a holomorphic disk. Source: 09-subdivision.tex:365–379. -/
theorem holomorphic_real_of_real_near {F : ℂ → ℂ} {R t : ℝ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 R)) (ht : |t| < R)
    (hreal : ∀ᶠ s : ℝ in 𝓝 t, (F (s : ℂ)).im = 0) :
    ∀ s : ℝ, |s| < R → (F (s : ℂ)).im = 0 := by
  have ha : AnalyticOnNhd ℝ (fun s : ℝ => (F (s : ℂ)).im) (Ioo (-R) R) := by
    intro s hs
    have hs' : (s : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using
        abs_lt.mpr hs
    exact (Complex.imCLM.analyticAt _).comp
      (((hF _ hs').restrictScalars).comp (Complex.ofRealCLM.analyticAt _))
  have hzero := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_Ioo (-R) R).isPreconnected (abs_lt.mp ht) hreal
  exact fun s hs => hzero (abs_lt.mp hs)

theorem holomorphic_jet_analytic {F : ℂ → ℂ} {U : Set ℂ}
    (hF : AnalyticOnNhd ℂ F U) (n : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv n F) U := by
  simpa only [iteratedDeriv_eq_iterate] using hF.iterated_deriv n

theorem holomorphic_jet_hasDerivAt {F : ℂ → ℂ} {U : Set ℂ}
    (hF : AnalyticOnNhd ℂ F U) (n : ℕ) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (iteratedDeriv n F) (iteratedDeriv (n + 1) F z) z := by
  rw [iteratedDeriv_succ]
  exact ((holomorphic_jet_analytic hF n) z hz).differentiableAt.hasDerivAt

/-- Every complex state jet is real on the real diameter once the field
itself is real there. Source: 09-subdivision.tex:355–379. -/
theorem holomorphic_jets_im_eq_zero {F : ℂ → ℂ} {R : ℝ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 R))
    (hreal : ∀ t : ℝ, |t| < R → (F (t : ℂ)).im = 0) :
    ∀ n : ℕ, ∀ t : ℝ, |t| < R → (iteratedDeriv n F (t : ℂ)).im = 0 := by
  intro n
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hreal
  | succ n ih =>
    intro t ht
    have ht' : (t : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using ht
    have hd := holomorphic_jet_hasDerivAt hF n ht'
    have him : HasDerivAt (fun s : ℝ => (iteratedDeriv n F (s : ℂ)).im)
        (iteratedDeriv (n + 1) F (t : ℂ)).im t := by
      simpa only [Function.comp_def, Complex.imCLM_apply] using
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd.comp_ofReal
    have hnear : (fun s : ℝ => (iteratedDeriv n F (s : ℂ)).im) =ᶠ[𝓝 t] 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp ht)] with s hs
      exact ih s (abs_lt.mpr hs)
    have hzero := hnear.deriv_eq
    simpa only [him.deriv, Pi.zero_def, deriv_const] using hzero

/-- Real differentiation agrees with taking the real part of each complex
jet on the open real diameter. Source: 09-subdivision.tex:355–379. -/
theorem real_iteratedDeriv_eq_complex_re {F : ℂ → ℂ} {R : ℝ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 R)) :
    ∀ n : ℕ, ∀ t : ℝ, |t| < R →
      iteratedDeriv n (fun s : ℝ => (F (s : ℂ)).re) t =
        (iteratedDeriv n F (t : ℂ)).re := by
  intro n
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro t ht
    have ht' : (t : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using ht
    have hnear : iteratedDeriv n (fun s : ℝ => (F (s : ℂ)).re) =ᶠ[𝓝 t]
        (fun s : ℝ => (iteratedDeriv n F (s : ℂ)).re) := by
      filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp ht)] with s hs
      exact ih s (abs_lt.mpr hs)
    rw [iteratedDeriv_succ, hnear.deriv_eq]
    exact (holomorphic_jet_hasDerivAt hF n ht').real_of_complex.deriv

#print axioms holomorphic_real_of_real_near
#print axioms holomorphic_jet_analytic
#print axioms holomorphic_jet_hasDerivAt
#print axioms holomorphic_jets_im_eq_zero
#print axioms real_iteratedDeriv_eq_complex_re

end Hilbert16.ScalarSubdivision
