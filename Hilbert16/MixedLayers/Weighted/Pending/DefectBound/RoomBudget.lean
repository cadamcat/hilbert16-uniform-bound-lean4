import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Exponential budgets for shifted presentation arguments -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Fixed ordinary factors on the inner ball and the finite exponent vectors bound
every shifted argument by one exponential of the retained real-scale budget. -/
theorem shifted_budget (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (j : Fin m) (x : ComplexSpace (n + k)) (s : ℝ), 0 ≤ s →
      complexOrdinaryPart x ∈ Metric.ball (complexify b) X.radius →
      (∀ l : Fin m, j ≤ l → |(flagScales X.baseExtension x l).re| ≤ s) →
      ∀ t, ‖(X.basePres ν hν).shifted j.val t x‖ ≤ Real.exp (C * (s + 1)) := by
  classical
  let P := X.basePres ν hν
  have hinside : Metric.closedBall (complexify b) (2 * X.radius) ⊆ P.ordinaryDomain := by
    intro x hx
    rw [show P.ordinaryDomain = X.baseData.ordinaryDomain from X.basePres_ordinary ν hν]
    exact X.ball_inside (Metric.closedBall_subset_ball (by linarith [X.radius_pos]) hx)
  choose B hB using fun t : Fin P.count =>
    (isCompact_closedBall (complexify b) (2 * X.radius)).exists_bound_of_continuousOn
      ((P.factor_analytic t).continuousOn.mono hinside)
  let C : ℝ := 1 + (∑ t : Fin P.count, max 0 (B t)) +
    ∑ t : Fin P.count, ∑ l : Fin m, |P.exponent t l|
  have hsumB : 0 ≤ ∑ t : Fin P.count, max 0 (B t) :=
    Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  have hsumE : 0 ≤ ∑ t : Fin P.count, ∑ l : Fin m, |P.exponent t l| :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hfactor (t : Fin P.count) (x : ComplexSpace n)
      (hx : x ∈ Metric.ball (complexify b) X.radius) : ‖P.factor t x‖ ≤ C := by
    have hb := hB t x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith [X.radius_pos]) hx))
    have hs : max 0 (B t) ≤ ∑ q : Fin P.count, max 0 (B q) :=
      Finset.single_le_sum (fun q _ => le_max_left 0 (B q)) (Finset.mem_univ t)
    dsimp [C]
    linarith [le_max_right 0 (B t)]
  have hcoeff (t : Fin P.count) : (∑ l : Fin m, |P.exponent t l|) ≤ C := by
    have hs : (∑ l : Fin m, |P.exponent t l|) ≤
        ∑ q : Fin P.count, ∑ l : Fin m, |P.exponent q l| :=
      Finset.single_le_sum (f := fun q : Fin P.count => ∑ l : Fin m, |P.exponent q l|)
        (fun q _ => Finset.sum_nonneg (fun l _ => abs_nonneg (P.exponent q l)))
        (Finset.mem_univ t)
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro j x s hs hx hscale t
  have hterm (l : Fin m) :
      -(if j.val ≤ l.val then ((P.exponent t l : ℂ) * flagScales X.baseExtension x l) else 0).re ≤
        |P.exponent t l| * s := by
    split_ifs with hjl
    · have hret := hscale l (Fin.le_def.mpr hjl)
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      calc
        -(P.exponent t l * (flagScales X.baseExtension x l).re)
            ≤ |P.exponent t l * (flagScales X.baseExtension x l).re| := neg_le_abs _
        _ = |P.exponent t l| * |(flagScales X.baseExtension x l).re| := abs_mul _ _
        _ ≤ |P.exponent t l| * s := mul_le_mul_of_nonneg_left hret (abs_nonneg _)
    · simpa using mul_nonneg (abs_nonneg (P.exponent t l)) hs
  have hsum :
      (-(∑ l : Fin m, if j.val ≤ l.val then
        (P.exponent t l : ℂ) * flagScales X.baseExtension x l else 0)).re ≤ C * s := by
    calc
      _ = ∑ l : Fin m, -(if j.val ≤ l.val then
          (P.exponent t l : ℂ) * flagScales X.baseExtension x l else 0).re := by simp
      _ ≤ ∑ l : Fin m, |P.exponent t l| * s := Finset.sum_le_sum (fun l _ => hterm l)
      _ = (∑ l : Fin m, |P.exponent t l|) * s := by rw [Finset.sum_mul]
      _ ≤ C * s := mul_le_mul_of_nonneg_right (hcoeff t) hs
  change ‖P.shifted j.val t x‖ ≤ _
  rw [FlagPresentation.shifted, flagShiftFrom, norm_mul, Complex.norm_exp]
  calc
    _ ≤ Real.exp (C * s) * C := mul_le_mul (Real.exp_le_exp.mpr hsum)
      (hfactor t _ hx) (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp (C * s) * Real.exp C :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp C]) (Real.exp_pos _).le
    _ = Real.exp (C * (s + 1)) := by rw [← Real.exp_add]; congr 1; ring

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
