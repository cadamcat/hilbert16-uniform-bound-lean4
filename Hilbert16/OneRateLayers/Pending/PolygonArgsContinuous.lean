import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.PassageSetup
/-!
# Joint continuity of the polygon arguments
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. As for analyticity: `Complex.log` is continuous on the slit plane (`continuousAt_clog`), `σ ↦ (σ : ℂ)` is continuous, products, quotients by `q ≠ 0` and `Complex.exp` are continuous; handle `Fin.append` coordinatewise (`continuous_pi`, `Fin.addCases`). Use `ContinuousAt.continuousWithinAt` at each point of the (open) set. -/
/-- The velocity, the rescaled slow time and the endpoint layers of a polygon segment are jointly continuous in the clock, the bounded arguments and the segment parameter. -/
theorem continuousOn_polygonArguments (S : LayerSpec) (j : Fin 3) :
    ContinuousOn (fun x : (ℂ × LayerBoundedPoint S) × ℝ =>
      (polygonVelocity x.1.1 j, polygonPoint x.1.1 j x.2 / x.1.1,
        layerFastProfile S x.1.1 (polygonPoint x.1.1 j x.2) x.1.2)) {x | 0 < x.1.1.re} := by
  refine continuousOn_of_forall_continuousAt ?_
  intro x hx
  have hq : ContinuousAt (fun y : (ℂ × LayerBoundedPoint S) × ℝ => y.1.1) x := by
    fun_prop
  have hσc : ContinuousAt (fun y : (ℂ × LayerBoundedPoint S) × ℝ => (y.2 : ℂ)) x := by
    fun_prop
  have hlog : ContinuousAt
      (fun y : (ℂ × LayerBoundedPoint S) × ℝ => Complex.log y.1.1) x := by
    apply ContinuousAt.clog hq
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hx)
  have hmidvel : ContinuousAt
      (fun y : (ℂ × LayerBoundedPoint S) × ℝ =>
        y.1.1 - 2 * Complex.log y.1.1) x := by
    exact hq.sub (continuousAt_const.mul hlog)
  have hvel : ContinuousAt
      (fun y : (ℂ × LayerBoundedPoint S) × ℝ => polygonVelocity y.1.1 j) x := by
    fin_cases j
    · simpa [polygonVelocity, polygonOffset] using hlog
    · simpa [polygonVelocity, polygonOffset] using hmidvel
    · simpa [polygonVelocity, polygonOffset] using hlog
  have hmidpoint : ContinuousAt
      (fun y : (ℂ × LayerBoundedPoint S) × ℝ =>
        Complex.log y.1.1 + (y.2 : ℂ) *
          (y.1.1 - 2 * Complex.log y.1.1)) x := by
    exact hlog.add (hσc.mul hmidvel)
  have hendpoint : ContinuousAt
      (fun y : (ℂ × LayerBoundedPoint S) × ℝ =>
        y.1.1 - Complex.log y.1.1 + (y.2 : ℂ) * Complex.log y.1.1) x := by
    exact (hq.sub hlog).add (hσc.mul hlog)
  have hpoint : ContinuousAt
      (fun y : (ℂ × LayerBoundedPoint S) × ℝ => polygonPoint y.1.1 j y.2) x := by
    fin_cases j
    ·
      simp [polygonPoint, polygonStart, polygonVelocity, polygonOffset]
      exact hσc.mul hlog
    ·
      simp [polygonPoint, polygonStart, polygonVelocity, polygonOffset]
      exact hmidpoint
    ·
      simp [polygonPoint, polygonStart, polygonVelocity, polygonOffset]
      exact hendpoint
  have hqminuspoint : ContinuousAt
      (fun y : (ℂ × LayerBoundedPoint S) × ℝ => y.1.1 - polygonPoint y.1.1 j y.2) x :=
    hq.sub hpoint
  have hprofile : ContinuousAt
      (fun y : (ℂ × LayerBoundedPoint S) × ℝ =>
        layerFastProfile S y.1.1 (polygonPoint y.1.1 j y.2) y.1.2) x := by
    apply continuousAt_pi.2
    intro i
    cases i using Fin.addCases with
    | left i =>
        simp only [layerFastProfile, Fin.append_left]
        have hw : ContinuousAt (fun y : (ℂ × LayerBoundedPoint S) × ℝ => y.1.2.1 i) x := by
          fun_prop
        have hexp : ContinuousAt
            (fun y : (ℂ × LayerBoundedPoint S) × ℝ =>
              Complex.exp (-(S.left.weight i : ℂ) * polygonPoint y.1.1 j y.2)) x := by
          apply Complex.continuous_exp.continuousAt.comp
          exact continuousAt_const.neg.mul hpoint
        exact hw.mul hexp
    | right i =>
        simp only [layerFastProfile, Fin.append_right]
        have hw : ContinuousAt (fun y : (ℂ × LayerBoundedPoint S) × ℝ => y.1.2.2.1 i) x := by
          fun_prop
        have hexp : ContinuousAt
            (fun y : (ℂ × LayerBoundedPoint S) × ℝ =>
              Complex.exp (-(S.right.weight i : ℂ) *
                (y.1.1 - polygonPoint y.1.1 j y.2))) x := by
          apply Complex.continuous_exp.continuousAt.comp
          exact continuousAt_const.neg.mul hqminuspoint
        exact hw.mul hexp
  have hratio : ContinuousAt
      (fun y : (ℂ × LayerBoundedPoint S) × ℝ => polygonPoint y.1.1 j y.2 / y.1.1) x := by
    apply hpoint.div hq
    intro hzero
    have hre : x.1.1.re = 0 := by simpa using congrArg Complex.re hzero
    exact (ne_of_gt hx) hre
  exact hvel.prodMk (hratio.prodMk hprofile)

end Hilbert16.OneRateLayers
