import Mathlib.Analysis.Analytic.Order
import Hilbert16.Preparation.LocalComplexification
/-!
# Vanishing order under local complexification

A complex analytic extension of a real analytic function has the same finite
vanishing order. Restriction of its factorization to the real line determines
the exponent uniquely.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- Local complexification preserves the finite vanishing order of a real analytic function. -/
theorem analyticOrderAt_complexification {f : ℝ → ℝ} {F : ℂ → ℂ} {d : ℕ}
    (hf : AnalyticAt ℝ f 0) (hF : AnalyticAt ℂ F 0)
    (hext : ∀ᶠ (x : ℝ) in 𝓝 0, F (x : ℂ) = (f x : ℂ))
    (horder : analyticOrderAt f 0 = (d : ℕ∞)) :
    analyticOrderAt F 0 = (d : ℕ∞) := by
  have htend : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.tendsto (0 : ℝ)
  have hFnonzero : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), F z = 0 := by
    intro hFzero
    have hfzero : ∀ᶠ x in 𝓝 (0 : ℝ), f x = 0 := by
      filter_upwards [hext, htend.eventually hFzero] with x hx hz
      exact Complex.ofReal_eq_zero.mp (hx.symm.trans hz)
    have htop : analyticOrderAt f 0 = ⊤ := analyticOrderAt_eq_top.mpr hfzero
    have hbad : (d : ℕ∞) = ⊤ := horder.symm.trans htop
    simp at hbad
  obtain ⟨m, H, hH, hH0, hFH⟩ :=
    hF.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hFnonzero
  obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_eq_natCast.mp horder
  have hgc : AnalyticAt ℝ (fun x : ℝ => (g x : ℂ)) 0 :=
    (Complex.ofRealCLM.analyticAt (g 0)).comp hg
  have hgc0 : (g 0 : ℂ) ≠ 0 := by exact_mod_cast hg0
  have hcastFactor : ∀ᶠ x in 𝓝 (0 : ℝ),
      (f x : ℂ) = (x - 0) ^ d • (g x : ℂ) := by
    filter_upwards [hfg] with x hx
    change Complex.ofRealCLM (f x) = (x - 0) ^ d • Complex.ofRealCLM (g x)
    rw [hx, map_smul]
  have hHr : AnalyticAt ℝ (fun x : ℝ => H (x : ℂ)) 0 :=
    (hH.restrictScalars (𝕜 := ℝ)).comp_of_eq
      (Complex.ofRealCLM.analyticAt 0) (map_zero Complex.ofRealCLM)
  have hrestFactor : ∀ᶠ x in 𝓝 (0 : ℝ),
      (f x : ℂ) = (x - 0) ^ m • H (x : ℂ) := by
    filter_upwards [hext, htend.eventually hFH] with x hx hz
    rw [hx] at hz
    simpa only [sub_zero, smul_eq_mul, RCLike.real_smul_eq_coe_mul,
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using hz
  have hdm : d = m := AnalyticAt.unique_eventuallyEq_pow_smul_nonzero
    (f := fun x : ℝ => (f x : ℂ)) (z₀ := 0)
    ⟨_, hgc, hgc0, hcastFactor⟩ ⟨_, hHr, by simpa using hH0, hrestFactor⟩
  subst m
  exact hF.analyticOrderAt_eq_natCast.mpr ⟨H, hH, hH0, hFH⟩

end Hilbert16.Preparation
