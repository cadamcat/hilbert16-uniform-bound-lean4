import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SeamDerivatives
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SeamValues
/-!
# Cutoff derivatives vanish away from the active transition

Outside the active strip the cutoff is locally constant. Inside a wider
strip its directional derivative is bounded using its own smooth width,
so no derivative or upper bound of the original collar width is needed.
Source: 03-separation.tex:270–294,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The logarithmic derivative bound uses only the actual center and
smooth active width, throughout the entire forward ray. -/
theorem probe_seam_directional_log_bound_tight {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    {sign : Bool} {g w : ℝ → ℝ} {S : ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Ioi S))
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Ioi S))
    (hwpos : ∀ u, S < u → 0 < w u) {z : ℂ} (hz : S < z.re)
    {direction : ℂ} (hdir : direction ∈ ({1, Complex.I} : Finset ℂ)) :
    logPlusNorm (fderiv ℝ (probeSeamValue sign g w) z direction) ≤
      Real.log (max 1 (M * (1 + |deriv g z.re| + |deriv w z.re|) / w z.re)) := by
  have hwz : 0 < w z.re := hwpos z.re hz
  by_cases hactive : |signedHeight sign z - g z.re| ≤ w z.re
  · have hbound := probe_seam_directional_log_bound hM0 hM hg hw hwpos hz
      (cw := w) hwz.le hactive hdir
    convert hbound using 1
    congr 3
    rw [mul_div_cancel_left₀ _ hwz.ne']
  · let arg : ℂ → ℝ := fun v => 1 / 2 + (signedHeight sign v - g v.re) / w v.re
    have hgcont : ContinuousAt (fun v : ℂ => g v.re) z :=
      (hg.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hz)).comp Complex.continuous_re.continuousAt
    have hwcont : ContinuousAt (fun v : ℂ => w v.re) z :=
      (hw.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hz)).comp Complex.continuous_re.continuousAt
    have hhcont : ContinuousAt (signedHeight sign) z := by
      unfold signedHeight
      exact continuousAt_const.mul Complex.continuous_im.continuousAt
    have harg : ContinuousAt arg z :=
      continuousAt_const.add ((hhcont.sub hgcont).div hwcont hwz.ne')
    have hconstant : (probeSeamValue sign g w =ᶠ[𝓝 z] fun _ => (0 : ℂ)) ∨
        (probeSeamValue sign g w =ᶠ[𝓝 z] fun _ => (1 : ℂ)) := by
      rcases lt_or_ge (signedHeight sign z - g z.re) 0 with hneg | hnonneg
      · left
        have hleft : signedHeight sign z - g z.re < -w z.re := by
          rw [abs_of_neg hneg] at hactive
          linarith
        have ha : arg z < 0 := by
          dsimp [arg]
          have hdiv : (signedHeight sign z - g z.re) / w z.re < -1 :=
            (div_lt_iff₀ hwz).mpr (by linarith)
          linarith
        filter_upwards [harg.eventually (Iio_mem_nhds ha)] with v hv
        change (Real.smoothTransition (arg v) : ℂ) = 0
        exact_mod_cast Real.smoothTransition.zero_of_nonpos hv.le
      · right
        have hright : w z.re < signedHeight sign z - g z.re := by
          rw [abs_of_nonneg hnonneg] at hactive
          exact lt_of_not_ge hactive
        have ha : 1 < arg z := by
          dsimp [arg]
          have hdiv : 1 < (signedHeight sign z - g z.re) / w z.re :=
            (lt_div_iff₀ hwz).mpr (by linarith)
          linarith
        filter_upwards [harg.eventually (Ioi_mem_nhds ha)] with v hv
        change (Real.smoothTransition (arg v) : ℂ) = 1
        exact_mod_cast Real.smoothTransition.one_of_one_le hv.le
    have hzero : fderiv ℝ (probeSeamValue sign g w) z = 0 := by
      rcases hconstant with heq | heq
      · rw [heq.fderiv_eq, fderiv_const_apply]
      · rw [heq.fderiv_eq, fderiv_const_apply]
    rw [hzero]
    simp only [zero_apply, logPlusNorm, norm_zero, max_eq_left zero_le_one,
      Real.log_one]
    exact Real.log_nonneg (le_max_left _ _)

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
