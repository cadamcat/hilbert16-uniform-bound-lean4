import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralBall.Lipschitz
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralBall.ScalePerturb
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Motion of complex clocks on small balls up to the leading node

On balls of radius `ε₀ (C₀ W)^{-(m+1)}` about points of the inner chart ball whose scales from a
band `j ≤ g.leadingNode 0` onward are bounded by `W ≥ 1`, the ordinary part stays in the doubled
chart ball and the complex clocks move by less than `1/2`.
Source: `08-mixed.tex:100–127,1140–1151`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- On balls of radius `ε₀ (C₀ W)^{-(m+1)}` about points of the chart ball whose scales from a band
`j ≤ g.leadingNode 0` on are `≤ W`, the ordinary part stays in the doubled chart ball and the
complex clocks move by less than `1/2`. Source: `08-mixed.tex:100–127,1140–1151`. -/
theorem smallCentral_ball_motion {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) :
    ∃ C₀ ε₀ : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ ε₀ ≤ κ.radius ∧
      ∀ j ≤ g.leadingNode 0, ∀ W : ℝ, 1 ≤ W → ∀ x₀ : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius →
        (∀ l : Fin m, j ≤ l → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
        ∀ x ∈ Metric.ball x₀ (ε₀ / (C₀ * W) ^ (m + 1)),
          complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) ∧
            dist ((fastChartData A).point x).1 ((fastChartData A).point x₀).1 < 1 / 2 := by
  choose Lb hLb using fun l : Fin m => smallCentral_background_lipschitz κ l
  choose Lc hLc using fun c : Fin 2 => smallCentral_clock_lipschitz κ c
  let Λ : ℝ := (∑ l : Fin m, Lb l) + ∑ c : Fin 2, Lc c
  have hLbSum : 0 ≤ ∑ l : Fin m, Lb l := Finset.sum_nonneg fun l _ => (hLb l).1
  have hLcSum : 0 ≤ ∑ c : Fin 2, Lc c := Finset.sum_nonneg fun c _ => (hLc c).1
  have hΛ : 0 ≤ Λ := by dsimp [Λ]; linarith
  have hLbLe (l : Fin m) : Lb l ≤ Λ := by
    have hsingle : Lb l ≤ ∑ q : Fin m, Lb q :=
      Finset.single_le_sum (fun q _ => (hLb q).1) (Finset.mem_univ l)
    dsimp [Λ]; linarith
  have hLcLe (c : Fin 2) : Lc c ≤ Λ := by
    have hsingle : Lc c ≤ ∑ q : Fin 2, Lc q :=
      Finset.single_le_sum (fun q _ => (hLc q).1) (Finset.mem_univ c)
    dsimp [Λ]; linarith
  let ScClock : ℝ := ∑ c : Fin 2, ∑ l : Fin m,
    |clockCoefficients (A.clockExpression c) l|
  have hScClock : 0 ≤ ScClock := by positivity
  let ε₀ : ℝ := min (min (κ.radius / 2) (1 / (4 * (1 + Λ + ScClock)))) (1 / 2)
  have hε₀pos : 0 < ε₀ := by
    have hradius : 0 < κ.radius / 2 := div_pos κ.radius_pos (by norm_num)
    have hdenom : 0 < 4 * (1 + Λ + ScClock) := by positivity
    have hfrac : 0 < 1 / (4 * (1 + Λ + ScClock)) := one_div_pos.mpr hdenom
    exact lt_min (lt_min hradius hfrac) (by norm_num)
  have hε₀rad : ε₀ ≤ κ.radius := by
    calc
      ε₀ ≤ min (κ.radius / 2) (1 / (4 * (1 + Λ + ScClock))) := min_le_left _ _
      _ ≤ κ.radius / 2 := min_le_left _ _
      _ ≤ κ.radius := by linarith [κ.radius_pos]
  have hε₀halfRadius : ε₀ ≤ κ.radius / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₀half : ε₀ ≤ 1 / 2 := min_le_right _ _
  have hε₀small : ε₀ ≤ 1 / (4 * (1 + Λ + ScClock)) :=
    (min_le_left _ _).trans (min_le_right _ _)
  let Sc : ℝ := ∑ i : Fin m, ∑ q : Fin m, |F.coefficient i q|
  let C₀ : ℝ := max 1 (max (Λ + 1) (4 * (1 + Sc)))
  have hC₀ : 1 ≤ C₀ := le_max_left _ _
  have hC₀Λ : Λ + 1 ≤ C₀ :=
    (le_max_left (Λ + 1) (4 * (1 + Sc))).trans (le_max_right 1 (max (Λ + 1) (4 * (1 + Sc))))
  have hC₀Sc : 4 * (1 + Sc) ≤ C₀ :=
    (le_max_right (Λ + 1) (4 * (1 + Sc))).trans (le_max_right 1 (max (Λ + 1) (4 * (1 + Sc))))
  refine ⟨C₀, ε₀, hC₀, hε₀pos, hε₀rad, ?_⟩
  intro j hj W hW x₀ hx₀ hscales x hx
  have h01 : g.leadingNode 0 < g.leadingNode 1 := by
    simpa [otherMixedClock] using g.dominant_earlier
  have hjnode (c : Fin 2) : j ≤ g.leadingNode c := by
    fin_cases c
    · exact hj
    · exact le_trans hj h01.le
  have hcoefzero (c : Fin 2) (l : Fin m) (hlj : l < j) :
      clockCoefficients (A.clockExpression c) l = 0 := by
    rw [g.primary_eq c]
    exact g.leading_before c l (lt_of_lt_of_le hlj (hjnode c))
  have hdist : ‖x - x₀‖ < ε₀ / (C₀ * W) ^ (m + 1) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hCW : 1 ≤ C₀ * W := by nlinarith [hC₀, hW]
  have hCWpos : 0 < C₀ * W := lt_of_lt_of_le zero_lt_one hCW
  have hdenompos : 0 < (C₀ * W) ^ (m + 1) := by positivity
  have hdenomone : 1 ≤ (C₀ * W) ^ (m + 1) := one_le_pow₀ hCW
  have hradle : ε₀ / (C₀ * W) ^ (m + 1) ≤ ε₀ := by
    rw [div_le_iff₀ hdenompos]
    nlinarith [hε₀pos, hdenomone]
  have hordproj :
      ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x - x₀))).mpr
    intro q
    simpa [complexOrdinaryPart, Pi.sub_apply] using
      (norm_le_pi_norm (x - x₀) (Fin.castAdd k q))
  have hfreex (t : Fin k) :
      ‖complexFreePart x t - complexFreePart x₀ t‖ ≤ ‖x - x₀‖ := by
    simpa [complexFreePart, Pi.sub_apply] using
      (norm_le_pi_norm (x - x₀) (Fin.natAdd n t))
  have hordmove : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ < ε₀ :=
    hordproj.trans_lt (hdist.trans_le hradle)
  have hx₀dist : dist (complexOrdinaryPart x₀) (fun i => (b i : ℂ)) < κ.radius :=
    Metric.mem_ball.mp hx₀
  have hOrdinaryBall :
      complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) := by
    apply Metric.mem_ball.mpr
    have horddist : dist (complexOrdinaryPart x) (complexOrdinaryPart x₀) < ε₀ := by
      simpa only [dist_eq_norm] using hordmove
    calc
      dist (complexOrdinaryPart x) (fun i => (b i : ℂ)) ≤
          dist (complexOrdinaryPart x) (complexOrdinaryPart x₀) +
            dist (complexOrdinaryPart x₀) (fun i => (b i : ℂ)) := dist_triangle _ _ _
      _ < ε₀ + κ.radius := add_lt_add horddist hx₀dist
      _ ≤ κ.radius / 2 + κ.radius := add_le_add hε₀halfRadius le_rfl
      _ < 2 * κ.radius := by linarith [κ.radius_pos]
  have hxclosed : complexOrdinaryPart x ∈
      Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.mem_closedBall.mpr (Metric.mem_ball.mp hOrdinaryBall).le
  have hx₀closed : complexOrdinaryPart x₀ ∈
      Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.mem_closedBall.mpr (le_trans hx₀dist.le (by linarith [κ.radius_pos]))
  let d : ℝ := ‖x - x₀‖
  have hdnonneg : 0 ≤ d := by positivity
  let δ : ℝ := (Λ + 1) * d
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hB : ∀ l : Fin m,
      ‖(fastExtension D).background (complexOrdinaryPart x) l -
        (fastExtension D).background (complexOrdinaryPart x₀) l‖ ≤ δ := by
    intro l
    have hlip := (hLb l).2 (complexOrdinaryPart x) hxclosed
      (complexOrdinaryPart x₀) hx₀closed
    calc
      ‖(fastExtension D).background (complexOrdinaryPart x) l -
          (fastExtension D).background (complexOrdinaryPart x₀) l‖ ≤
          Lb l * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ := hlip
      _ ≤ Lb l * d := mul_le_mul_of_nonneg_left hordproj (hLb l).1
      _ ≤ Λ * d := mul_le_mul_of_nonneg_right (hLbLe l) hdnonneg
      _ ≤ δ := by dsimp [δ]; nlinarith [hΛ, hdnonneg]
  have hX : ∀ t : Fin k, j ≤ F.freeNode t →
      ‖complexFreePart x t - complexFreePart x₀ t‖ ≤ δ := by
    intro t _
    have h := hfreex t
    dsimp [δ, d]
    nlinarith [hΛ, norm_nonneg (x - x₀)]
  have hZ : ∀ l : Fin m, j ≤ l →
      ‖flagScaleVector F ((fastExtension D).background (complexOrdinaryPart x₀))
            (complexFreePart x₀) l‖ ≤ W := by
    intro l hl
    simpa [flagScales] using hscales l hl
  have hQ : 4 * (1 + Sc) * W ≤ C₀ * W :=
    mul_le_mul_of_nonneg_right hC₀Sc (by linarith [hW])
  have hLambdaQ : Λ + 1 ≤ C₀ * W := le_trans hC₀Λ (by nlinarith [hC₀, hW])
  have hscaled : d * (C₀ * W) ^ (m + 1) < ε₀ :=
    (lt_div_iff₀ hdenompos).mp (by simpa [d] using hdist)
  have hQpow : (4 * (1 + Sc) * W) ^ m ≤ (C₀ * W) ^ m :=
    pow_le_pow_left₀ (by positivity) hQ m
  have hscaleSmall : δ * (4 * (1 + Sc) * W) ^ m ≤ ε₀ := by
    have hmul : δ * (4 * (1 + Sc) * W) ^ m ≤ d * (C₀ * W) ^ (m + 1) := by
      calc
        δ * (4 * (1 + Sc) * W) ^ m ≤ δ * (C₀ * W) ^ m :=
          mul_le_mul_of_nonneg_left hQpow hδ
        _ = ((Λ + 1) * d) * (C₀ * W) ^ m := by simp [δ]
        _ ≤ ((C₀ * W) * d) * (C₀ * W) ^ m :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hLambdaQ hdnonneg)
            (pow_nonneg hCWpos.le m)
        _ = d * (C₀ * W) ^ (m + 1) := by rw [pow_succ]; ring
    exact (hmul.trans_lt hscaled).le
  have hsmall : δ * (4 * (1 + Sc) * W) ^ m ≤ 1 := hscaleSmall.trans (by linarith [hε₀half])
  have hpert := small_flagScaleVector_perturb F j hW hδ hZ hB hX hsmall
  have hscaleMove : ∀ l : Fin m, j ≤ l →
      ‖flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l‖ ≤ ε₀ := by
    intro l hl
    calc
      ‖flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l‖ ≤
          δ * (4 * (1 + Sc) * W) ^ m := by simpa [flagScales] using hpert l hl
      _ ≤ ε₀ := hscaleSmall
  have hcoeffsum (c : Fin 2) :
      ∑ l : Fin m, |clockCoefficients (A.clockExpression c) l| ≤ ScClock :=
    Finset.single_le_sum
      (f := fun q : Fin 2 => ∑ l : Fin m, |clockCoefficients (A.clockExpression q) l|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ c)
  have hclock (c : Fin 2) :
      ‖flagComplexClock (fastExtension D) (A.clockExpression c)
          ((fastChartData A).clock c) x -
        flagComplexClock (fastExtension D) (A.clockExpression c)
          ((fastChartData A).clock c) x₀‖ < 1 / 2 := by
    have hsumdiff :
        (∑ l : Fin m, (clockCoefficients (A.clockExpression c) l : ℂ) *
            flagScales (fastExtension D) x l) -
          (∑ l : Fin m, (clockCoefficients (A.clockExpression c) l : ℂ) *
            flagScales (fastExtension D) x₀ l) =
          ∑ l : Fin m, (clockCoefficients (A.clockExpression c) l : ℂ) *
            (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hsum :
        ‖(∑ l : Fin m, (clockCoefficients (A.clockExpression c) l : ℂ) *
              flagScales (fastExtension D) x l) -
            (∑ l : Fin m, (clockCoefficients (A.clockExpression c) l : ℂ) *
              flagScales (fastExtension D) x₀ l)‖ ≤
          ScClock * ε₀ := by
      rw [hsumdiff]
      calc
        ‖∑ l : Fin m, (clockCoefficients (A.clockExpression c) l : ℂ) *
              (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)‖ ≤
            ∑ l : Fin m, ‖(clockCoefficients (A.clockExpression c) l : ℂ) *
              (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)‖ :=
                norm_sum_le _ _
        _ ≤ ∑ l : Fin m, |clockCoefficients (A.clockExpression c) l| * ε₀ := by
          apply Finset.sum_le_sum
          intro l _
          by_cases hlj : l < j
          · simp [hcoefzero c l hlj]
          · have hjl : j ≤ l := le_of_not_gt hlj
            calc
              ‖(clockCoefficients (A.clockExpression c) l : ℂ) *
                  (flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l)‖ =
                |clockCoefficients (A.clockExpression c) l| *
                  ‖flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l‖ := by
                    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              _ ≤ |clockCoefficients (A.clockExpression c) l| * ε₀ :=
                mul_le_mul_of_nonneg_left (hscaleMove l hjl) (abs_nonneg _)
        _ = (∑ l : Fin m, |clockCoefficients (A.clockExpression c) l|) * ε₀ := by
          rw [← Finset.sum_mul]
        _ ≤ ScClock * ε₀ := mul_le_mul_of_nonneg_right (hcoeffsum c) hε₀pos.le
    have hrem :
        ‖((fastChartData A).clock c).value (complexOrdinaryPart x) -
          ((fastChartData A).clock c).value (complexOrdinaryPart x₀)‖ ≤ Λ * ε₀ := by
      have hlip := (hLc c).2 (complexOrdinaryPart x) hxclosed
        (complexOrdinaryPart x₀) hx₀closed
      calc
        ‖((fastChartData A).clock c).value (complexOrdinaryPart x) -
            ((fastChartData A).clock c).value (complexOrdinaryPart x₀)‖ ≤
            Lc c * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ := hlip
        _ ≤ Lc c * ε₀ := mul_le_mul_of_nonneg_left hordmove.le (hLc c).1
        _ ≤ Λ * ε₀ := mul_le_mul_of_nonneg_right (hLcLe c) hε₀pos.le
    have hdecomp :
        flagComplexClock (fastExtension D) (A.clockExpression c)
            ((fastChartData A).clock c) x -
          flagComplexClock (fastExtension D) (A.clockExpression c)
            ((fastChartData A).clock c) x₀ =
          ((∑ l : Fin m, (clockCoefficients (A.clockExpression c) l : ℂ) *
                flagScales (fastExtension D) x l) -
            (∑ l : Fin m, (clockCoefficients (A.clockExpression c) l : ℂ) *
                flagScales (fastExtension D) x₀ l)) +
          (((fastChartData A).clock c).value (complexOrdinaryPart x) -
            ((fastChartData A).clock c).value (complexOrdinaryPart x₀)) := by
      simp only [flagComplexClock]; abel
    have htotal :
        ‖flagComplexClock (fastExtension D) (A.clockExpression c)
            ((fastChartData A).clock c) x -
          flagComplexClock (fastExtension D) (A.clockExpression c)
            ((fastChartData A).clock c) x₀‖ ≤ (ScClock + Λ) * ε₀ := by
      rw [hdecomp]
      calc
        _ ≤ ‖(∑ l : Fin m, (clockCoefficients (A.clockExpression c) l : ℂ) *
                flagScales (fastExtension D) x l) -
            (∑ l : Fin m, (clockCoefficients (A.clockExpression c) l : ℂ) *
                flagScales (fastExtension D) x₀ l)‖ +
          ‖((fastChartData A).clock c).value (complexOrdinaryPart x) -
            ((fastChartData A).clock c).value (complexOrdinaryPart x₀)‖ := norm_add_le _ _
        _ ≤ ScClock * ε₀ + Λ * ε₀ := add_le_add hsum hrem
        _ = (ScClock + Λ) * ε₀ := by ring
    have hfraction : (ScClock + Λ) * ε₀ ≤ 1 / 4 := by
      have hnonneg : 0 ≤ ScClock + Λ := add_nonneg hScClock hΛ
      have hden : 0 < 4 * (1 + Λ + ScClock) := by positivity
      calc
        (ScClock + Λ) * ε₀ ≤ (ScClock + Λ) * (1 / (4 * (1 + Λ + ScClock))) :=
          mul_le_mul_of_nonneg_left hε₀small hnonneg
        _ = (ScClock + Λ) / (4 * (1 + Λ + ScClock)) := by simp [div_eq_mul_inv]
        _ ≤ 1 / 4 := by rw [div_le_iff₀ hden]; nlinarith [hScClock, hΛ]
    exact lt_of_le_of_lt htotal (by linarith)
  have hpair :
      ‖((fastChartData A).point x).1 - ((fastChartData A).point x₀).1‖ < 1 / 2 := by
    change max
      ‖flagComplexClock (fastExtension D) (A.clockExpression 0)
          ((fastChartData A).clock 0) x -
        flagComplexClock (fastExtension D) (A.clockExpression 0)
          ((fastChartData A).clock 0) x₀‖
      ‖flagComplexClock (fastExtension D) (A.clockExpression 1)
          ((fastChartData A).clock 1) x -
        flagComplexClock (fastExtension D) (A.clockExpression 1)
          ((fastChartData A).clock 1) x₀‖ < 1 / 2
    exact max_lt (hclock 0) (hclock 1)
  exact ⟨hOrdinaryBall, by simpa only [dist_eq_norm] using hpair⟩

end Hilbert16.MixedLayers
