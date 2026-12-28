import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.PassageSetup
/-!
# Analyticity of the polygon arguments in the clock and amplitudes
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem analyticAt_finAppend {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {m n : ℕ} {f : V → ComplexSpace m} {g : V → ComplexSpace n}
    {x : V} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => Fin.append (f y) (g y)) x := by
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp hf) i
  · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp hg) i

private theorem analyticAt_clog_on_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ Complex.log z :=
  analyticAt_clog hz

/- Proof sketch. `Complex.log` is analytic on the slit plane, which contains `{0 < re q}` (`analyticAt_clog`, `Complex.mem_slitPlane_of_pos_re` or similar). `polygonStart`, `polygonVelocity`, `polygonPoint` are polynomial in `q` and `log q` (`fin_cases j`, `Matrix.cons_val`). Division by `q ≠ 0` is analytic. Each coordinate of `layerFastProfile` is a coordinate of `p.2.1` or `p.2.2.1` times `exp` of an analytic function; use `AnalyticAt.prod`, `analyticAt_pi_iff`-style coordinatewise analyticity and `Fin.addCases` for `Fin.append`. -/
/-- The velocity, the rescaled slow time and the endpoint layers of a polygon segment are analytic in the clock and the bounded arguments on the right half-plane. -/
theorem analyticOnNhd_polygonArguments (S : LayerSpec) (j : Fin 3) (σ : ℝ) :
    AnalyticOnNhd ℂ (fun p : ℂ × LayerBoundedPoint S =>
      (polygonVelocity p.1 j, polygonPoint p.1 j σ / p.1,
        layerFastProfile S p.1 (polygonPoint p.1 j σ) p.2)) {p | 0 < p.1.re} := by
  intro p hp
  change 0 < p.1.re at hp
  have hq : AnalyticAt ℂ (fun p : ℂ × LayerBoundedPoint S => p.1) p := analyticAt_fst
  have hlog : AnalyticAt ℂ (fun p : ℂ × LayerBoundedPoint S => Complex.log p.1) p :=
    (analyticAt_clog_on_slitPlane (Complex.mem_slitPlane_iff.mpr (Or.inl hp))).comp hq
  have hvelocity : AnalyticAt ℂ (fun p : ℂ × LayerBoundedPoint S =>
      polygonVelocity p.1 j) p := by
    fin_cases j
    · simpa [polygonVelocity, polygonOffset] using hlog
    · simpa [polygonVelocity, polygonOffset, smul_eq_mul] using
        hq.fun_sub (analyticAt_const.fun_mul hlog)
    · simpa [polygonVelocity, polygonOffset] using hlog
  have hstart : AnalyticAt ℂ (fun p : ℂ × LayerBoundedPoint S =>
      polygonStart p.1 j) p := by
    fin_cases j
    · simpa [polygonStart, polygonOffset] using (analyticAt_const :
        AnalyticAt ℂ (fun _ : ℂ × LayerBoundedPoint S => (0 : ℂ)) p)
    · simpa [polygonStart, polygonOffset] using hlog
    · simpa [polygonStart, polygonOffset, Pi.sub_apply] using hq.fun_sub hlog
  have hpoint : AnalyticAt ℂ (fun p : ℂ × LayerBoundedPoint S =>
      polygonPoint p.1 j σ) p := by
    simpa [polygonPoint, smul_eq_mul] using
      hstart.fun_add (analyticAt_const.fun_mul hvelocity)
  have hq_ne : p.1 ≠ 0 := by
    intro h
    rw [h] at hp
    exact (lt_irrefl 0) hp
  have hrescaled : AnalyticAt ℂ (fun p : ℂ × LayerBoundedPoint S =>
      polygonPoint p.1 j σ / p.1) p := hpoint.div hq hq_ne
  have hleftArg : AnalyticAt ℂ (fun p : ℂ × LayerBoundedPoint S => p.2.1) p :=
    analyticAt_fst.comp analyticAt_snd
  have hrightArg : AnalyticAt ℂ (fun p : ℂ × LayerBoundedPoint S => p.2.2.1) p :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  have hleftCoord (i : Fin S.left.count) :
      AnalyticAt ℂ (fun p : ℂ × LayerBoundedPoint S => p.2.1 i) p :=
    (analyticAt_pi_iff.mp hleftArg) i
  have hrightCoord (i : Fin S.right.count) :
      AnalyticAt ℂ (fun p : ℂ × LayerBoundedPoint S => p.2.2.1 i) p :=
    (analyticAt_pi_iff.mp hrightArg) i
  have hqMinusPoint : AnalyticAt ℂ (fun p : ℂ × LayerBoundedPoint S =>
      p.1 - polygonPoint p.1 j σ) p := hq.sub hpoint
  have hprofileLeft : AnalyticAt ℂ
      (fun p : ℂ × LayerBoundedPoint S => fun i : Fin S.left.count =>
        p.2.1 i * Complex.exp (-(S.left.weight i : ℂ) * polygonPoint p.1 j σ)) p := by
    apply AnalyticAt.pi
    intro i
    apply (hleftCoord i).mul
    apply AnalyticAt.cexp'
    exact analyticAt_const.mul hpoint
  have hprofileRight : AnalyticAt ℂ
      (fun p : ℂ × LayerBoundedPoint S => fun i : Fin S.right.count =>
        p.2.2.1 i * Complex.exp (-(S.right.weight i : ℂ) *
          (p.1 - polygonPoint p.1 j σ))) p := by
    apply AnalyticAt.pi
    intro i
    apply (hrightCoord i).mul
    apply AnalyticAt.cexp'
    exact analyticAt_const.mul hqMinusPoint
  have hprofile : AnalyticAt ℂ (fun p : ℂ × LayerBoundedPoint S =>
      layerFastProfile S p.1 (polygonPoint p.1 j σ) p.2) p := by
    unfold layerFastProfile
    exact analyticAt_finAppend hprofileLeft hprofileRight
  exact hvelocity.prod (hrescaled.prod hprofile)

end Hilbert16.OneRateLayers
