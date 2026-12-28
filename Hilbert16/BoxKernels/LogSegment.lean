import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.BoxKernels.NozeroNormalized
/-!
# Logarithmic segment between two proposed clocks

The normalized clock between endpoint logarithms `u` and `v` is the affine
path `(1 - s) u + s v`. Its derivative is the signed increment `v - u`, and
the exponential of the segment is analytic in the endpoints and in time,
including when the increment vanishes.
Source: 10-terminal.tex:160–173,190–195.
-/

noncomputable section

namespace Hilbert16.BoxKernels

/-- Affine logarithmic clock from `u` at time `0` to `v` at time `1`. -/
def logSegment (u v s : ℝ) : ℝ := (1 - s) * u + s * v

theorem logSegment_zero (u v : ℝ) : logSegment u v 0 = u := by
  simp [logSegment]

theorem logSegment_one (u v : ℝ) : logSegment u v 1 = v := by
  simp [logSegment]

theorem logSegment_hasDerivAt (u v s : ℝ) : HasDerivAt (logSegment u v) (v - u) s := by
  have hlin : logSegment u v = fun t => u + t * (v - u) := by
    ext t
    simp [logSegment]
    ring
  rw [hlin]
  simpa [one_mul, id] using ((hasDerivAt_id s).mul_const (v - u)).const_add u

/-- The clock value recovered from the segment is analytic in both endpoint
logarithms and in normalized time. -/
theorem logSegment_exp_analytic (p : ℝ × ℝ × ℝ) :
    AnalyticAt ℝ (fun q : ℝ × ℝ × ℝ => Real.exp (logSegment q.1 q.2.1 q.2.2)) p := by
  have hseg : AnalyticAt ℝ (fun q : ℝ × ℝ × ℝ => logSegment q.1 q.2.1 q.2.2) p := by
    have hu : AnalyticAt ℝ (fun q : ℝ × ℝ × ℝ => q.1) p := analyticAt_fst
    have hv : AnalyticAt ℝ (fun q : ℝ × ℝ × ℝ => q.2.1) p :=
      analyticAt_fst.comp analyticAt_snd
    have hs : AnalyticAt ℝ (fun q : ℝ × ℝ × ℝ => q.2.2) p :=
      analyticAt_snd.comp analyticAt_snd
    have hone : AnalyticAt ℝ (fun q : ℝ × ℝ × ℝ => (1 : ℝ) - q.2.2) p :=
      analyticAt_const.sub hs
    exact (hone.mul hu).add (hs.mul hv)
  exact hseg.rexp'

#print axioms logSegment_hasDerivAt
#print axioms logSegment_exp_analytic

end Hilbert16.BoxKernels
