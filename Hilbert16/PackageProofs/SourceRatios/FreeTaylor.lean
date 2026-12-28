import Mathlib.Analysis.Complex.RealDeriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.SourceRatios.FreeScaleDisks
/-!
# Quadratic Taylor remainder for free exponentials

Source: 03-separation.tex:640–655,959–1001.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

/-- Two mean-value estimates give a quadratic complex remainder on a
segment, without an integral formula or coordinate injectivity. -/
theorem norm_complex_linear_remainder_le {f : ℂ → ℂ} {a z : ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ w ∈ segment ℝ a z, AnalyticAt ℂ f w)
    (hsecond : ∀ w ∈ segment ℝ a z, ‖iteratedDeriv 2 f w‖ ≤ M) :
    ‖f z - f a - (z - a) * deriv f a‖ ≤ M * ‖z - a‖ ^ 2 := by
  have hs : Convex ℝ (segment ℝ a z) := convex_segment a z
  have ha := left_mem_segment ℝ a z
  have hz := right_mem_segment ℝ a z
  have hball : segment ℝ a z ⊆ Metric.closedBall a ‖z - a‖ :=
    (convex_closedBall a ‖z - a‖).segment_subset
      (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [Metric.mem_closedBall, dist_eq_norm])
  have hnear (w : ℂ) (hw : w ∈ segment ℝ a z) : ‖w - a‖ ≤ ‖z - a‖ :=
    mem_closedBall_iff_norm.mp (hball hw)
  have hdiff (w : ℂ) (hw : w ∈ segment ℝ a z) :
      ‖deriv f w - deriv f a‖ ≤ M * ‖z - a‖ := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun v hv => (hf v hv).deriv.differentiableAt)
      (fun v hv => by simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using hsecond v hv)
      hs ha hw
    exact h.trans (mul_le_mul_of_nonneg_left (hnear w hw) hM)
  have hg (w : ℂ) (hw : w ∈ segment ℝ a z) :
      HasDerivAt (fun v => f v - (v - a) * deriv f a) (deriv f w - deriv f a) w := by
    simpa only [one_mul, Pi.sub_apply, id_eq] using! (hf w hw).differentiableAt.hasDerivAt.sub
      (((hasDerivAt_id w).sub_const a).mul_const (deriv f a))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hg w hw).hasDerivWithinAt) hdiff hs ha hz
  convert h using 1
  · congr 1
    ring
  · ring

/-- A point on a vertical segment has the same real coordinate and no
larger absolute imaginary coordinate than its outer endpoint. -/
theorem vertical_segment_bounds {z w : ℂ} (hw : w ∈ segment ℝ (z.re : ℂ) z) :
    w.re = z.re ∧ |w.im| ≤ |z.im| := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  have hre (q : ℝ) (w : ℂ) : (q • w).re = q * w.re := Complex.reCLM.map_smul q w
  have him (q : ℝ) (w : ℂ) : (q • w).im = q * w.im := Complex.imCLM.map_smul q w
  constructor
  · simp only [Complex.add_re, hre, Complex.ofReal_re]
    rw [← add_mul, hab, one_mul]
  · simp only [Complex.add_im, him, Complex.ofReal_im, mul_zero,
      zero_add, abs_mul, abs_of_nonneg hb]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith only [ha, hab])

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The original free exponential has exactly its specified real scale. -/
theorem free_exp_eq_reference_on_real (P : FreePath F) (t : Fin k) {u : ℝ}
    (hu : P.start < u) : Complex.exp (P.freeLog u t) = (P.scale (F.freeNode t) u : ℂ) := by
  have hlog : P.freeLog u t = (P.referenceLog (F.freeNode t) u : ℂ) := by
    apply Complex.ext
    · exact (P.free_agreement t u hu).symm
    · simpa only [Complex.ofReal_im] using P.freeLog_real u hu t
  rw [hlog, ← Complex.ofReal_exp]
  rfl

/-- Restriction to the real ray identifies the FULL complex derivative,
including its imaginary part, with the actual reference scale-rate term. -/
theorem hasDerivAt_free_exp_on_real (P : FreePath F) (t : Fin k) {u : ℝ}
    (hu : P.start < u) :
    HasDerivAt (fun z => Complex.exp (P.freeLog z t))
      ((P.scale (F.freeNode t) u * P.rate (F.freeNode t) u : ℝ) : ℂ) (u : ℂ) := by
  have han := (analyticAt_pi_iff.mp (P.freeLog_analytic u (P.ray u hu)) t).cexp
  have hc := han.differentiableAt.hasDerivAt
  have hs : HasDerivAt (fun v : ℝ => (P.scale (F.freeNode t) v : ℂ))
      ((P.scale (F.freeNode t) u * P.rate (F.freeNode t) u : ℝ) : ℂ) u :=
    (((P.referenceLog_smooth (F.freeNode t)).differentiable (by simp) u).hasDerivAt.exp).ofReal_comp
  have heq : (fun v : ℝ => Complex.exp (P.freeLog v t)) =ᶠ[𝓝 u]
      (fun v => (P.scale (F.freeNode t) v : ℂ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact free_exp_eq_reference_on_real P t hv
  have hd := hc.comp_ofReal.unique (hs.congr_of_eventuallyEq heq)
  rwa [hd] at hc

end Hilbert16.PackageProofs.SourceRatios
