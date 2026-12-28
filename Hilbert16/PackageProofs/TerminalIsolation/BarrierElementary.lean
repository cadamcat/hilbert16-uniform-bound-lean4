import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Order.Fin.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.Maximum
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.RootLogarithms
/-!
# Positive tilted exponentials and eventual exponential dominance

Source: 03-separation.tex:462–475.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem terminalAbs_lateralSign (sign : Bool) : |lateralSign sign| = 1 := by
  cases sign <;> simp [lateralSign]

theorem cos_half_le_cos_add {θ δ : ℝ} (hθ : |θ| < Real.pi / 2)
    (hδ : |δ| ≤ (Real.pi / 2 - |θ|) / 2) : Real.cos θ / 2 ≤ Real.cos (θ + δ) := by
  set φ := Real.pi / 2 - |θ| with hφ
  have hφpos : 0 < φ := by linarith
  have hθ0 : 0 ≤ |θ| := abs_nonneg θ
  have hδ0 : 0 ≤ |δ| := abs_nonneg δ
  have hpi := Real.pi_pos
  have h1 : Real.cos (|θ| + |δ|) ≤ Real.cos (θ + δ) := by
    rw [← Real.cos_abs (θ + δ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_add_le θ δ)
  have h2 : Real.cos (|θ| + |δ|) = Real.sin (φ - |δ|) := by
    rw [← Real.sin_pi_div_two_sub]
    congr 1
    rw [hφ]
    ring
  have h3 : Real.sin (φ / 2) ≤ Real.sin (φ - |δ|) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have h4 : Real.cos θ = Real.sin φ := by
    rw [← Real.cos_abs θ, hφ, Real.sin_pi_div_two_sub]
  have h5 : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  have h6 : 0 ≤ Real.sin (φ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h7 : Real.cos (φ / 2) ≤ 1 := Real.cos_le_one _
  have h8 : Real.sin φ ≤ 2 * Real.sin (φ / 2) := by
    rw [h5]
    nlinarith
  rw [h4]
  linarith

theorem eventually_mul_one_add_pow_le_exp (K : ℝ) (N : ℕ) :
    ∀ᶠ y : ℝ in atTop, K * (1 + y) ^ N ≤ Real.exp y := by
  have h1 : Tendsto (fun y : ℝ => (1 + y) ^ N * Real.exp (-(1 + y))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 := h1.const_mul (|K| * Real.exp 1 + 1)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 0]
    with y hy hy0
  have hpos : 0 ≤ (1 + y) ^ N := by positivity
  have e1 : Real.exp (-(1 + y)) = Real.exp (-1) * Real.exp (-y) := by
    rw [← Real.exp_add]
    ring_nf
  have hexp : 0 < Real.exp y := Real.exp_pos y
  have key : (|K| * Real.exp 1 + 1) * ((1 + y) ^ N * Real.exp (-1)) ≤ Real.exp y := by
    have := hy
    rw [e1] at this
    have h3 : Real.exp (-y) = (Real.exp y)⁻¹ := Real.exp_neg y
    rw [h3] at this
    have := mul_le_mul_of_nonneg_right this.le hexp.le
    rw [show (|K| * Real.exp 1 + 1) *
        ((1 + y) ^ N * (Real.exp (-1) * (Real.exp y)⁻¹)) * Real.exp y =
        (|K| * Real.exp 1 + 1) * ((1 + y) ^ N * Real.exp (-1)) by field_simp] at this
    linarith
  have h4 : K * (1 + y) ^ N ≤ |K| * (1 + y) ^ N :=
    mul_le_mul_of_nonneg_right (le_abs_self K) hpos
  have h5 : |K| * (1 + y) ^ N =
      (|K| * Real.exp 1) * ((1 + y) ^ N * Real.exp (-1)) := by
    rw [show |K| * Real.exp 1 * ((1 + y) ^ N * Real.exp (-1)) =
      |K| * (1 + y) ^ N * (Real.exp 1 * Real.exp (-1)) by ring,
      ← Real.exp_add]
    simp
  have h6 : (|K| * Real.exp 1) * ((1 + y) ^ N * Real.exp (-1)) ≤
      (|K| * Real.exp 1 + 1) * ((1 + y) ^ N * Real.exp (-1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

theorem terminalLog_tilt_lower {L z : ℂ} {a : ℝ}
    (ha : 0 < a) (hangle : |L.im| < Real.pi / 2)
    (htilt : a * |z.im| ≤ (Real.pi / 2 - |L.im|) / 2) :
    Real.exp (a * z.re) / 2 * (Complex.exp L).re ≤
      (Complex.exp L * Complex.exp ((a : ℂ) * z)).re := by
  have hδ : |a * z.im| ≤ (Real.pi / 2 - |L.im|) / 2 := by
    simpa only [abs_mul, abs_of_pos ha] using htilt
  have htrig := cos_half_le_cos_add hangle hδ
  rw [← Complex.exp_add, Complex.exp_re, Complex.exp_re]
  have hre : (L + (a : ℂ) * z).re = L.re + a * z.re := by
    simp [Complex.add_re, Complex.mul_re]
  have him : (L + (a : ℂ) * z).im = L.im + a * z.im := by
    simp [Complex.add_im, Complex.mul_im]
  rw [hre, him, Real.exp_add]
  have key := mul_le_mul_of_nonneg_left htrig
    (show 0 ≤ Real.exp L.re * Real.exp (a * z.re) by positivity)
  calc
    Real.exp (a * z.re) / 2 * (Real.exp L.re * Real.cos L.im) =
        Real.exp L.re * Real.exp (a * z.re) * (Real.cos L.im / 2) := by ring
    _ ≤ _ := key

end Hilbert16.PackageProofs.TerminalIsolation
