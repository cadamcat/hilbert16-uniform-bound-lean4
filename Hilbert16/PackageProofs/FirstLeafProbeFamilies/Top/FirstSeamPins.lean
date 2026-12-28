import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SeamValues
/-!
# Global smooth cutoff and local pure values for the first join

The active width is a smooth minorant of the original collar width.
The explicit cutoff is locally constant below the good contour and above
the active interval, with fixed buffers at the original collar endpoints.
Source: 03-separation.tex:270–294,379–411.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The actual transition placed inside the upper half of the collar. -/
def probeFirstCutoff {sign : Bool} (B : BandRoom sign) (w : ℝ → ℝ) : ℂ → ℂ :=
  probeSeamValue sign (fun u => B.good u + w u / 4) (fun u => w u / 2)

theorem probeFirstCutoff_contDiffOn {sign : Bool} (B : BandRoom sign)
    (w : ℝ → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hpos : ∀ u, B.start < u → 0 < w u) :
    ContDiffOn ℝ (⊤ : ℕ∞) (probeFirstCutoff B w) {z : ℂ | B.start < z.re} :=
  probeSeamValue_contDiffOn (B.smooth_good.add (hw.contDiffOn.div_const 4))
    (hw.contDiffOn.div_const 2) (fun u hu => half_pos (hpos u hu))

theorem probeFirstCutoff_zero {sign : Bool} (B : BandRoom sign) (w : ℝ → ℝ)
    (hpos : ∀ u, B.start < u → 0 < w u) {z : ℂ}
    (hz : B.start < z.re) (h : signedHeight sign z ≤ B.good z.re) :
    probeFirstCutoff B w z = 0 := by
  apply probeSeamValue_zero (half_pos (hpos z.re hz))
  linarith

theorem probeFirstCutoff_one {sign : Bool} (B : BandRoom sign) (w : ℝ → ℝ)
    (hpos : ∀ u, B.start < u → 0 < w u) {z : ℂ}
    (hz : B.start < z.re) (h : B.good z.re + w z.re / 2 ≤ signedHeight sign z) :
    probeFirstCutoff B w z = 1 := by
  apply probeSeamValue_one (half_pos (hpos z.re hz))
  linarith

theorem probeFirstCutoff_eventually_zero {sign : Bool} (B : BandRoom sign) (w : ℝ → ℝ)
    (hpos : ∀ u, B.start < u → 0 < w u) {z : ℂ}
    (hz : B.start < z.re) (h : signedHeight sign z < B.good z.re) :
    probeFirstCutoff B w =ᶠ[𝓝 z] (fun _ => 0) := by
  have hh : Continuous (signedHeight sign) := continuous_const.mul Complex.continuous_im
  have hs := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
  have he := (isOpen_lt hh (B.continuous_good.comp Complex.continuous_re)).mem_nhds h
  filter_upwards [hs, he] with v hv hheight
  exact probeFirstCutoff_zero B w hpos hv hheight.le

theorem probeFirstCutoff_eventually_one {sign : Bool} (B : BandRoom sign) (w : ℝ → ℝ)
    (hw : Continuous w) (hpos : ∀ u, B.start < u → 0 < w u) {z : ℂ}
    (hz : B.start < z.re) (h : B.good z.re + w z.re / 2 < signedHeight sign z) :
    probeFirstCutoff B w =ᶠ[𝓝 z] (fun _ => 1) := by
  have hh : Continuous (signedHeight sign) := continuous_const.mul Complex.continuous_im
  have hs := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
  have hg : Continuous (fun v : ℂ => B.good v.re + w v.re / 2) :=
    (B.continuous_good.comp Complex.continuous_re).add
      ((hw.comp Complex.continuous_re).div_const 2)
  have he := (isOpen_lt hg hh).mem_nhds h
  filter_upwards [hs, he] with v hv hheight
  exact probeFirstCutoff_one B w hpos hv hheight.le

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
