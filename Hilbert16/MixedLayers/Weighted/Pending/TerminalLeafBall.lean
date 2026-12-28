import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.TerminalTaylor
import Hilbert16.MixedLayers.Weighted.Pending.TerminalValue
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.MatchesFinite
/-! # Uniform analytic balls for weighted terminal values -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- For a nonnegative charge the terminal value is a finite sum of Taylor coefficients times factors
of the final bin; it is analytic and uniformly bounded on the balls about the box room. -/
private theorem weightedLeaf_ball_of_nonneg (X : MixedWeightedChart word A) (e : Space m)
    (hν : 0 ≤ X.charge e) :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ w ∈ X.boxRoom,
      AnalyticOnNhd ℂ (X.leafValue e) (Metric.ball w r) ∧
        ∀ w' ∈ Metric.ball w r, ‖X.leafValue e w'‖ ≤ M := by
  let ν := X.charge e
  let bin := X.finalBin e
  let P := X.pres ν hν true bin
  obtain ⟨ρ, M₀, hρ, hzs⟩ := X.final_zero_section_bound ν hν bin
  have hfin := P.matches_finite m le_rfl e
  have hAn : AnalyticOnNhd ℂ P.value (X.wideRoom ν hν true bin) :=
    X.wide_analytic ν hν true bin
  have hdomEq : P.ordinaryDomain = X.baseData.ordinaryDomain :=
    X.basePres_ordinary ν hν
  -- Uniform bounds of the factors on the closed ball of radius `2 radius`.
  have hsub : Metric.closedBall (fun j => (b j : ℂ)) (2 * X.radius) ⊆ P.ordinaryDomain := by
    rw [hdomEq]
    exact (Metric.closedBall_subset_ball (by linarith [X.radius_pos])).trans X.ball_inside
  have hKf : ∀ t : Fin P.count, ∃ K : ℝ, 0 ≤ K ∧
      ∀ z ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * X.radius), ‖P.factor t z‖ ≤ K := by
    intro t
    obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
      ((P.factor_analytic t).continuousOn.mono hsub)
    exact ⟨max C₁ 0, le_max_right _ _, fun z hz => (hC₁ z hz).trans (le_max_left _ _)⟩
  choose Kb hKb0 hKb using hKf
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min (ρ / 2) X.radius := ⟨_, rfl⟩
  have hrpos : 0 < r := by
    rw [hr]
    exact lt_min (half_pos hρ) X.radius_pos
  have hrρ : r ≤ ρ / 2 := by
    rw [hr]
    exact min_le_left _ _
  have hrR : r ≤ X.radius := by
    rw [hr]
    exact min_le_right _ _
  have hM₁ : 0 ≤ max M₀ 0 := le_max_right _ _
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  have hinv : ∀ β : Fin P.count → ℕ, 0 ≤ ∏ t, (ρ / 2)⁻¹ ^ β t := fun β =>
    Finset.prod_nonneg fun t _ => pow_nonneg (inv_nonneg.mpr hρ2.le) _
  refine ⟨r, ∑ β ∈ hfin.toFinset, (max M₀ 0 * ∏ t, (ρ / 2)⁻¹ ^ β t) * ∏ t, Kb t ^ β t,
    hrpos, ?_, ?_⟩
  · apply Finset.sum_nonneg
    intro β _
    exact mul_nonneg (mul_nonneg hM₁ (hinv β))
      (Finset.prod_nonneg fun t _ => pow_nonneg (hKb0 t) _)
  intro w hw
  have hwball : w ∈ Metric.ball (fun j => (b j : ℂ)) X.radius := (X.boxRoom_sub hw).2
  have hid : ∀ w' : ComplexSpace n, X.leafValue e w' =
      ∑ β ∈ hfin.toFinset, smallTaylorCoeff P.value (0, w') β *
        ∏ t, P.factor t w' ^ β t := by
    intro w'
    unfold MixedWeightedChart.leafValue
    rw [dif_pos hν]
    exact terminalTaylor_extract_eq P e hfin w'
  have hdist : ∀ w' ∈ Metric.ball w r, ‖w' - w‖ < r := fun w' hw' => by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hw'
  -- The slot polydisc of radius `ρ / 2` about `(0, w')` lies in the wide room, with the value bounded.
  have hwide : ∀ w' ∈ Metric.ball w r, ∀ Y : Fin P.count → ℂ,
      (∀ t, ‖Y t‖ ≤ ρ / 2) →
        (Y, w') ∈ X.wideRoom ν hν true bin ∧ ‖P.value (Y, w')‖ ≤ max M₀ 0 := by
    intro w' hw' Y hY
    have hd := hdist w' hw'
    have h := hzs w hw (Y, w') (fun t => (hY t).trans (by linarith)) (by
      show ‖w' - w‖ ≤ ρ
      linarith)
    exact ⟨h.1, h.2.trans (le_max_left _ _)⟩
  have hfacball : ∀ w' ∈ Metric.ball w r,
      w' ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * X.radius) := by
    intro w' hw'
    rw [Metric.mem_closedBall]
    have h1 := dist_triangle w' w (fun j => (b j : ℂ))
    have h2 : dist w' w < r := Metric.mem_ball.mp hw'
    have h3 : dist w (fun j => (b j : ℂ)) < X.radius := Metric.mem_ball.mp hwball
    linarith
  have hcoef : ∀ β : Fin P.count → ℕ,
      AnalyticOnNhd ℂ (fun w' => smallTaylorCoeff P.value (0, w') β)
        (Metric.ball w r) := by
    intro β
    have hφ : AnalyticOnNhd ℂ (fun w' : ComplexSpace n => ((0 : Fin P.count → ℂ), w'))
        (Metric.ball w r) :=
      AnalyticOnNhd.prod analyticOnNhd_const analyticOnNhd_id
    have hmap : Set.MapsTo (fun w' : ComplexSpace n => ((0 : Fin P.count → ℂ), w'))
        (Metric.ball w r) (X.wideRoom ν hν true bin) := by
      intro w' hw'
      exact (hwide w' hw' 0 (fun t => by simp only [Pi.zero_apply, norm_zero]; linarith)).1
    exact (terminalTaylor_smallTaylorCoeff_analytic hAn β).comp hφ hmap
  have hfac : ∀ t : Fin P.count,
      AnalyticOnNhd ℂ (fun w' => P.factor t w') (Metric.ball w r) := by
    intro t
    have hdom : Metric.ball w r ⊆ P.ordinaryDomain := fun w' hw' => hsub (hfacball w' hw')
    exact (P.factor_analytic t).mono hdom
  have hterm : ∀ β : Fin P.count → ℕ,
      AnalyticOnNhd ℂ (fun w' => smallTaylorCoeff P.value (0, w') β *
        ∏ t, P.factor t w' ^ β t) (Metric.ball w r) := by
    intro β
    apply AnalyticOnNhd.mul (hcoef β)
    exact Finset.analyticOnNhd_fun_prod Finset.univ (fun t _ => (hfac t).pow (β t))
  refine ⟨?_, ?_⟩
  · have hfun : X.leafValue e = fun w' => ∑ β ∈ hfin.toFinset,
        smallTaylorCoeff P.value (0, w') β * ∏ t, P.factor t w' ^ β t :=
      funext hid
    rw [hfun]
    intro z hz
    apply Finset.analyticAt_fun_sum
    intro β _
    exact hterm β z hz
  · intro w' hw'
    rw [hid w']
    calc ‖∑ β ∈ hfin.toFinset, smallTaylorCoeff P.value (0, w') β *
            ∏ t, P.factor t w' ^ β t‖
        ≤ ∑ β ∈ hfin.toFinset, ‖smallTaylorCoeff P.value (0, w') β *
            ∏ t, P.factor t w' ^ β t‖ := norm_sum_le _ _
      _ ≤ ∑ β ∈ hfin.toFinset, (max M₀ 0 * ∏ t, (ρ / 2)⁻¹ ^ β t) * ∏ t, Kb t ^ β t := by
          apply Finset.sum_le_sum
          intro β _
          rw [norm_mul, norm_prod]
          refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun t _ => norm_nonneg _)
            (mul_nonneg hM₁ (hinv β))
          · exact terminalTaylor_smallTaylorCoeff_norm_le (X.wideRoom_open ν hν true bin) hAn
              hρ2 (fun Y hY => hwide w' hw' Y hY) β
          · apply Finset.prod_le_prod₀ (fun t _ => norm_nonneg _)
            intro t _
            rw [norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hKb t w' (hfacball w' hw')) _

/- Proof sketch. Fix e and split on nonnegative charge. The negative branch is zero. In the
other branch use final_zero_section_bound at X.charge e and X.finalBin e, before varying w.
The matching Taylor indices are finite; terminalTaylor_extract_eq writes the value as their sum.
Take r = min (ρ / 2) X.radius. The joint field bounds the slot polydiscs above every w' in ball w r;
terminalTaylor_smallTaylorCoeff_analytic and terminalTaylor_smallTaylorCoeff_norm_le control each
coefficient. Bound the finitely many analytic factors on closedBall b (2 * X.radius), contained
in baseData.ordinaryDomain by ball_inside. Take the finite sum of the product bounds.
Source: `08-mixed.tex:1230–1252,1375–1400`; `07-regular.tex:478–509`. -/
/-- Each terminal value has uniform bounded analytic balls about all points of the ordinary box.
Source: `08-mixed.tex:1230–1252,1375–1400`. -/
theorem MixedWeightedChart.leafValue_ball_bound (X : MixedWeightedChart word A) (e : Space m) :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ w ∈ X.boxRoom,
      AnalyticOnNhd ℂ (X.leafValue e) (Metric.ball w r) ∧
        ∀ w' ∈ Metric.ball w r, ‖X.leafValue e w'‖ ≤ M := by
  by_cases hν : 0 ≤ X.charge e
  · exact weightedLeaf_ball_of_nonneg X e hν
  · refine ⟨1, 0, one_pos, le_rfl, fun w _ => ⟨?_, fun w' _ => ?_⟩⟩
    · have hzero : X.leafValue e = fun _ => 0 := by
        funext _
        unfold MixedWeightedChart.leafValue
        rw [dif_neg hν]
      rw [hzero]
      exact analyticOnNhd_const
    · unfold MixedWeightedChart.leafValue
      rw [dif_neg hν, norm_zero]

end Hilbert16.MixedLayers
