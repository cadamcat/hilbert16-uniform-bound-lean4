import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
/-! # Gaussian convergence on squares about moving centers -/

noncomputable section
namespace Hilbert16.OrdinaryPacketPackages

open Filter
open scoped Topology

/- On a fixed square, the norm of z-center is bounded by 2*radius.
As delta tends to zero, the norm of -(delta*(z-center))^2 tends uniformly
to zero on that square. Apply continuity of Complex.exp at zero with an
epsilon neighborhood. The center cancels from the coordinate bounds. -/
/-- Shrinking Gaussian scales converge to one on each fixed square about
arbitrary moving centers.
Source: 02-flags.tex:338–347; 03-separation.tex:1146–1166,1288–1299. -/
theorem gaussian_squares_of_scale_zero (delta center : ℕ → ℝ)
    (hdelta : Tendsto delta atTop (nhds 0)) :
    ∀ radius epsilon : ℝ, 0 < radius → 0 < epsilon →
      ∀ᶠ a in atTop, ∀ z : ℂ,
        |z.re - center a| ≤ radius → |z.im| ≤ radius →
        ‖Complex.exp (-((delta a : ℂ) * (z - (center a : ℂ))) ^ 2) - 1‖ < epsilon := by
  intro radius epsilon hr he
  -- Continuity of `exp` at `0`, with `exp 0 = 1`, supplies a norm ball on which
  -- the exponential stays within `epsilon` of `1`.
  obtain ⟨δ, hδpos, hδ⟩ :=
    (Metric.continuousAt_iff.mp
      (Continuous.continuousAt (f := Complex.exp) (x := (0 : ℂ)) Complex.continuous_exp))
      epsilon he
  have hnear : ∀ {w : ℂ}, ‖w‖ < δ → ‖Complex.exp w - 1‖ < epsilon := by
    intro w hw
    have hw' : dist w (0 : ℂ) < δ := by rwa [dist_zero_right]
    simpa [Complex.exp_zero, dist_eq_norm] using hδ hw'
  -- On the square, `‖z - center‖ ≤ 2 * radius`, so the squared argument is at most
  -- `(2 * radius * |delta a|) ^ 2`, which tends to `0` with `delta`.
  have hscale : 0 < 2 * radius := mul_pos two_pos hr
  let thresh : ℝ := Real.sqrt δ / (2 * radius)
  have hthresh : 0 < thresh := div_pos (Real.sqrt_pos.mpr hδpos) hscale
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdelta) thresh hthresh
  refine eventually_atTop.mpr ⟨N, fun a ha z hre him => ?_⟩
  have habs : |delta a| < thresh := by
    simpa [dist_zero_right, Real.norm_eq_abs] using hN a ha
  let disp : ℂ := z - (center a : ℂ)
  have hdisp : ‖disp‖ ≤ 2 * radius := by
    have hre' : |disp.re| ≤ radius := by
      simpa [disp, Complex.sub_re, Complex.ofReal_re] using hre
    have him' : |disp.im| ≤ radius := by
      simpa [disp, Complex.sub_im, Complex.ofReal_im, sub_zero] using him
    calc
      ‖disp‖ ≤ |disp.re| + |disp.im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ radius + radius := add_le_add hre' him'
      _ = 2 * radius := by ring
  have hlin : 2 * radius * |delta a| < Real.sqrt δ := by
    calc
      2 * radius * |delta a| < 2 * radius * thresh := mul_lt_mul_of_pos_left habs hscale
      _ = Real.sqrt δ := by
        rw [show thresh = Real.sqrt δ / (2 * radius) from rfl, ← mul_div_assoc]
        exact mul_div_cancel_left₀ (Real.sqrt δ) hscale.ne'
  have hsq : (2 * radius * |delta a|) ^ 2 < δ := by
    rw [← Real.sq_sqrt hδpos.le]
    exact (sq_lt_sq₀ (mul_nonneg hscale.le (abs_nonneg _)) (Real.sqrt_nonneg _)).2 hlin
  have harg : ‖-((delta a : ℂ) * disp) ^ 2‖ < δ := by
    refine lt_of_le_of_lt ?_ hsq
    calc
      ‖-((delta a : ℂ) * disp) ^ 2‖ = (|delta a| * ‖disp‖) ^ 2 := by
        simp only [norm_neg, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (2 * radius * |delta a|) ^ 2 := by
        have hmul : |delta a| * ‖disp‖ ≤ 2 * radius * |delta a| := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hdisp (abs_nonneg _)
        exact (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
          (mul_nonneg hscale.le (abs_nonneg _))).2 hmul
  exact hnear harg

end Hilbert16.OrdinaryPacketPackages
