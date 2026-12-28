import Hilbert16.Blueprint.FlagCalculus.SeamCutoffs
import Hilbert16.Blueprint.FlagGeometry
/-! # The constant buffer of a prepared upper seam -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint
open scoped Topology

/-- A cutoff centred a quarter of the prepared width above the good contour
and of half that width is already locally constant above the full prepared
width. The strict spare buffer also gives vanishing derivative germs.
Source: `03-separation.tex:270–294`; `04-calculus.tex:115–127,972–1004`. -/
theorem preparedUpperSeam_eventuallyEq_one (sign : Bool) {good width : ℝ → ℝ} {z : ℂ}
    (contGood : ContinuousAt good z.re) (contWidth : ContinuousAt width z.re)
    (positive : 0 < width z.re) (beyond : good z.re + width z.re ≤ signedHeight sign z) :
    seamCutoffValue sign (fun u => good u + width u / 4) (fun u => width u / 2) =ᶠ[𝓝 z] fun _ => 1 := by
  have real := Complex.continuous_re.continuousAt (x := z)
  have goodAt := contGood.comp real
  have widthAt := contWidth.comp real
  have hHeight : ContinuousAt (signedHeight sign) z :=
    (continuous_const.mul Complex.continuous_im).continuousAt
  have spare : good z.re + width z.re / 2 < signedHeight sign z := by linarith
  filter_upwards [(continuousAt_const.eventually_lt widthAt positive),
    (goodAt.add (widthAt.div_const 2)).eventually_lt hHeight spare] with w widthPos away
  apply seamCutoffValue_eq_one_of_le (half_pos widthPos)
  change good w.re + width w.re / 4 + width w.re / 2 / 2 ≤ signedHeight sign w
  change good w.re + width w.re / 2 < signedHeight sign w at away
  linarith

/-- Every nonzero derivative of this upper seam is below the full prepared
width above the good contour. Source: `03-separation.tex:270–294`. -/
theorem preparedUpperSeam_fderiv_support (sign : Bool) {good width : ℝ → ℝ} {z : ℂ}
    (contGood : ContinuousAt good z.re) (contWidth : ContinuousAt width z.re) (positive : 0 < width z.re)
    (active : fderiv ℝ (seamCutoffValue sign (fun u => good u + width u / 4) (fun u => width u / 2)) z ≠ 0) :
    signedHeight sign z - good z.re < width z.re := by
  by_contra! away
  have h := preparedUpperSeam_eventuallyEq_one sign contGood contWidth positive (by linarith)
  apply active
  rw [h.fderiv_eq, fderiv_const_apply]

#print axioms preparedUpperSeam_eventuallyEq_one
#print axioms preparedUpperSeam_fderiv_support

end Hilbert16.CleanRoom
