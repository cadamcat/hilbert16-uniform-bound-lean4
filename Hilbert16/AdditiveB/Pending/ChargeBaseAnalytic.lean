import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # The continued passage on the wide clock rooms -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `additiveBComplexBounded C` is ℂ-linear and continuous (`Re`, `Im`, the layout,
slot projections), hence analytic, and `p ↦ (p.1, p.2.1, additiveBComplexBounded C p.2.2)` maps
the set into the record's domain `additiveBPassageDomain S Pc.threshold Pc.slope Pc.angle …`
(box `2 c …`, on the wide clock rooms of `additiveBLateralDomain`): the wide clock room is
monotone (`Pc.threshold ≤ θ₀`; `3 ‖q‖ < ‖Q‖` and `θ₀ < q.re` give `1 < ‖Q‖`, so
`Pc.slope log ‖Q‖ ≤ s₀ log ‖Q‖`; `α₀ ≤ Pc.angle` with positive real parts), and `7/4 < 2` with
positive radii. Compose with `Pc.analytic` (`AnalyticOnNhd.comp`). -/
/-- The continued residual passage, read on complex ambient points, is holomorphic on the wide
clock rooms inside the record's and the bounded room of fraction `7/4`.
Source: `06-additive.tex:62–107,129–163`. -/
private theorem additiveBComplexBounded_add_local {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) (w v : ComplexSpace a) :
    additiveBComplexBounded C (w + v) =
      additiveBComplexBounded C w + additiveBComplexBounded C v := by
  unfold additiveBComplexBounded
  have hre : (fun j : Fin a => ((w + v) j).re) =
      (fun j => (w j).re) + (fun j => (v j).re) := by
    ext j
    simp
  have him : (fun j : Fin a => ((w + v) j).im) =
      (fun j => (w j).im) + (fun j => (v j).im) := by
    ext j
    simp
  rw [hre, him, C.layout.map_add, C.layout.map_add]
  ext <;> simp [complexify] <;> ring

private theorem additiveBComplexBounded_smul_local {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) (z : ℂ) (w : ComplexSpace a) :
    additiveBComplexBounded C (z • w) = z • additiveBComplexBounded C w := by
  unfold additiveBComplexBounded
  have hre : (fun j : Fin a => ((z • w) j).re) =
      z.re • (fun j => (w j).re) - z.im • (fun j => (w j).im) := by
    ext j
    simp [smul_eq_mul]
  have him : (fun j : Fin a => ((z • w) j).im) =
      z.im • (fun j => (w j).re) + z.re • (fun j => (w j).im) := by
    ext j
    simp [smul_eq_mul]
    ring
  rw [hre, him]
  rw [C.layout.map_sub, C.layout.map_smul, C.layout.map_smul,
    C.layout.map_add, C.layout.map_smul, C.layout.map_smul]
  ext <;> apply Complex.ext <;>
    simp [complexify, smul_eq_mul, Complex.mul_re, Complex.mul_im] <;> ring

private theorem additiveBComplexBounded_analytic_local {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) :
    AnalyticOnNhd ℂ (additiveBComplexBounded C) Set.univ := by
  classical
  let B : ComplexSpace a →ₗ[ℂ] AdditiveBBoundedPoint S :=
    { toFun := additiveBComplexBounded C
      map_add' := additiveBComplexBounded_add_local C
      map_smul' := additiveBComplexBounded_smul_local C }
  let L : ComplexSpace a →L[ℂ] AdditiveBBoundedPoint S :=
    ⟨B, B.continuous_of_finiteDimensional⟩
  change AnalyticOnNhd ℂ B Set.univ
  exact L.analyticOnNhd _

theorem additiveBChargeBase_analytic {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} {P : AdditiveBCommonPrimitives A} {c θ : ℝ}
    (hc : 0 < c) (Pc : AdditiveBComplexPassage P c θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) {θ₀ s₀ α₀ : ℝ} (hθ₀ : Pc.threshold ≤ θ₀) (hs₀ : Pc.slope ≤ s₀)
    (hα₀ : α₀ ≤ Pc.angle) (upper : Bool) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ComplexSpace a => additiveBChargeBase Pc C p.1 p.2.1 p.2.2)
      {p | (p.1, p.2.1) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper ∧
        p.2.2 ∈ additiveBChargeRoom C
          (7 / 4 * (c * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
            (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
          (7 / 4 * (c * P.ordinaryRadius)) (7 / 4 * (c * P.ordinaryRadius))} := by
  classical
  let m₀ : ℝ := min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt
  let m : ℝ := min m₀ (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)
  let r : ℝ := c * m
  let o : ℝ := c * P.ordinaryRadius
  have hm : 0 < m := by
    dsimp [m, m₀]
    exact lt_min (lt_min (lt_min P.profileRadius_positive A.formal.fastRadius_positive)
      T.geometry.tilt_positive)
      (mul_pos (div_pos P.ordinaryRadius_positive T.stateRadius_positive)
        A.formal.fastRadius_positive)
  have hm_le : m ≤ m₀ := min_le_left _ _
  have hr : 0 < r := by
    dsimp [r]
    exact mul_pos hc hm
  have ho : 0 < o := by
    dsimp [o]
    exact mul_pos hc P.ordinaryRadius_positive
  have hprofileGap : 7 / 4 * r < 2 * c * m₀ := by
    calc
      7 / 4 * r < 2 * r := by nlinarith [hr]
      _ = 2 * c * m := by dsimp [r]; ring
      _ ≤ 2 * c * m₀ := mul_le_mul_of_nonneg_left hm_le (by linarith [hc])
  have hordinaryGap : 7 / 4 * o < 2 * c * P.ordinaryRadius := by
    calc
      7 / 4 * o < 2 * o := by nlinarith [ho]
      _ = 2 * c * P.ordinaryRadius := by dsimp [o]; ring
  have hthreshold : 1 < Pc.threshold :=
    lt_of_le_of_lt (le_max_left 1 T.geometry.threshold) Pc.threshold_large
  have hPcSlope : 1 < Pc.slope := by
    linarith [Pc.slope_large, Pc.margin_positive]
  have hanalytic :
      AnalyticOnNhd ℂ
        (fun p : ℂ × ℂ × ComplexSpace a =>
          (p.1, p.2.1, additiveBComplexBounded C p.2.2))
        {p | (p.1, p.2.1) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper ∧
          p.2.2 ∈ additiveBChargeRoom C (7 / 4 * r) (7 / 4 * o) (7 / 4 * o)} := by
    intro p hp
    have hfirst : AnalyticAt ℂ
        (fun z : ℂ × ℂ × ComplexSpace a => z.1) p :=
      (ContinuousLinearMap.fst ℂ ℂ (ℂ × ComplexSpace a)).analyticAt p
    have htail : AnalyticAt ℂ
        (fun z : ℂ × ℂ × ComplexSpace a => z.2) p :=
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ComplexSpace a)).analyticAt p
    have hsecond : AnalyticAt ℂ
        (fun z : ℂ × ℂ × ComplexSpace a => z.2.1) p :=
      ((ContinuousLinearMap.fst ℂ ℂ (ComplexSpace a)).analyticAt p.2).comp htail
    have hbounded : AnalyticAt ℂ (additiveBComplexBounded C) p.2.2 :=
      additiveBComplexBounded_analytic_local C p.2.2 (Set.mem_univ _)
    have hboundedSecond : AnalyticAt ℂ
        (fun y : ℂ × ComplexSpace a => additiveBComplexBounded C y.2) p.2 :=
      hbounded.comp ((ContinuousLinearMap.snd ℂ ℂ (ComplexSpace a)).analyticAt p.2)
    have hlast : AnalyticAt ℂ
        (fun z : ℂ × ℂ × ComplexSpace a => additiveBComplexBounded C z.2.2) p :=
      hboundedSecond.comp htail
    exact hfirst.prod (hsecond.prod hlast)
  have hmaps : Set.MapsTo
      (fun p : ℂ × ℂ × ComplexSpace a =>
        (p.1, p.2.1, additiveBComplexBounded C p.2.2))
      {p | (p.1, p.2.1) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper ∧
        p.2.2 ∈ additiveBChargeRoom C (7 / 4 * r) (7 / 4 * o) (7 / 4 * o)}
      (additiveBPassageDomain S Pc.threshold Pc.slope Pc.angle
        (2 * c * m₀) (2 * c * P.ordinaryRadius) (2 * c * P.ordinaryRadius)) := by
    intro p hp
    change (p.1, p.2.1) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper ∧
      p.2.2 ∈ additiveBChargeRoom C (7 / 4 * r) (7 / 4 * o) (7 / 4 * o) at hp
    rcases hp with ⟨hclockSrc, hroomSrc⟩
    change θ₀ < p.1.re ∧ 3 * ‖p.1‖ < ‖p.2.1‖ ∧
      s₀ * Real.log ‖p.2.1‖ < (p.2.1 - p.1).re ∧
      -(α₀ * p.1.re) < (if upper then p.1.im else -p.1.im) ∧
      -(α₀ * p.2.1.re) < (if upper then p.2.1.im else -p.2.1.im) at hclockSrc
    rcases hclockSrc with ⟨hthresholdSrc, hratio, hslopeSrc, hangleQSrc, hangleQOuterSrc⟩
    have hqre : 1 < p.1.re := by
      exact lt_trans hthreshold (lt_of_le_of_lt hθ₀ hthresholdSrc)
    have hqpositive : 0 < p.1.re := by linarith
    have hqnorm : 1 < ‖p.1‖ := lt_of_lt_of_le hqre (Complex.re_le_norm p.1)
    have hQnorm : 1 < ‖p.2.1‖ := by
      nlinarith [hratio, hqnorm]
    have hlog : 0 ≤ Real.log ‖p.2.1‖ := Real.log_nonneg (le_of_lt hQnorm)
    have hPcSlopePos : 0 < Pc.slope := by linarith
    have hs₀pos : 0 < s₀ := lt_of_lt_of_le hPcSlopePos hs₀
    have hslopeNonneg : 0 ≤ s₀ * Real.log ‖p.2.1‖ := mul_nonneg hs₀pos.le hlog
    have hrealGap : 0 < (p.2.1 - p.1).re := lt_of_le_of_lt hslopeNonneg hslopeSrc
    have hQre : 0 < p.2.1.re := by
      have heq : p.2.1.re = (p.2.1 - p.1).re + p.1.re := by simp
      rw [heq]
      linarith
    have hclock :
        (p.1, p.2.1) ∈ additiveWideClockRoom Pc.threshold Pc.slope Pc.angle upper := by
      change Pc.threshold < p.1.re ∧ 3 * ‖p.1‖ < ‖p.2.1‖ ∧
        Pc.slope * Real.log ‖p.2.1‖ < (p.2.1 - p.1).re ∧
        -(Pc.angle * p.1.re) < (if upper then p.1.im else -p.1.im) ∧
        -(Pc.angle * p.2.1.re) < (if upper then p.2.1.im else -p.2.1.im)
      refine ⟨lt_of_le_of_lt hθ₀ hthresholdSrc, hratio, ?_, ?_, ?_⟩
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs₀ hlog) hslopeSrc
      · have hmul := mul_le_mul_of_nonneg_right hα₀ hqpositive.le
        have hneg : -(Pc.angle * p.1.re) ≤ -(α₀ * p.1.re) := by linarith
        exact lt_of_le_of_lt hneg hangleQSrc
      · have hmul := mul_le_mul_of_nonneg_right hα₀ hQre.le
        have hneg : -(Pc.angle * p.2.1.re) ≤ -(α₀ * p.2.1.re) := by linarith
        exact lt_of_le_of_lt hneg hangleQOuterSrc
    have hboxSrc :
        additiveBComplexBounded C p.2.2 ∈ additiveBBoundedBox S
          (7 / 4 * r) (7 / 4 * o) (7 / 4 * o) := by
      change additiveBComplexBounded C p.2.2 ∈ additiveBBoundedBox S
        (7 / 4 * r) (7 / 4 * o) (7 / 4 * o) at hroomSrc
      exact hroomSrc
    rcases hboxSrc with ⟨hδ, hχ, he, hd, hz, hη⟩
    have hbox :
        additiveBComplexBounded C p.2.2 ∈ additiveBBoundedBox S
          (2 * c * m₀) (2 * c * P.ordinaryRadius) (2 * c * P.ordinaryRadius) :=
      ⟨lt_trans hδ hprofileGap, lt_trans hχ hprofileGap, lt_trans he hprofileGap,
        lt_trans hd hprofileGap, lt_trans hz hordinaryGap, lt_trans hη hordinaryGap⟩
    simp only [additiveBPassageDomain, additiveBLateralDomain]
    cases upper with
    | false => exact Or.inr ⟨hclock, hbox⟩
    | true => exact Or.inl ⟨hclock, hbox⟩
  simpa [Function.comp_def, additiveBChargeBase] using Pc.analytic.comp hanalytic hmaps

end Hilbert16.AdditiveB
