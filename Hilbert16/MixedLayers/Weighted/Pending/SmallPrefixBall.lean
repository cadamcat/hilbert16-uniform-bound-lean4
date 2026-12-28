import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastBaseUniformBound
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.GeometricGevrey
import Hilbert16.MixedLayers.GeometricGevreyDefs
import Hilbert16.MixedLayers.Pending.GevreyGrowthAbsorption
import Hilbert16.MixedLayers.Pending.GevreyParameters
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallActualSumDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallOptimalReplacement
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.ExtractBallScaled
import Hilbert16.MixedLayers.Weighted.Pending.FastJetParamAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.SmallExtractSmall
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleInverseFirst
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleUnitNeZero
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallTaylorOff
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.RoomBase
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.SmallWideRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalePerturb
import Hilbert16.OneRateLayers.Pending.InverseClockArgument
import Hilbert16.OneRateLayers.Pending.PrefixValueSmooth
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem fast_analytic_lipschitz_closedBall
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (f : ComplexSpace n → Y) (U : Set (ComplexSpace n))
    {c : ComplexSpace n} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball c (4 * ρ) ⊆ U) (hf : AnalyticOnNhd ℂ f U) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall c (2 * ρ), ∀ w' ∈ Metric.closedBall c (2 * ρ),
        ‖f w - f w'‖ ≤ L * ‖w - w'‖ := by
  let s := Metric.closedBall c (2 * ρ)
  have hs : IsCompact s := isCompact_closedBall _ _
  have hsub : s ⊆ U := by
    intro w hw
    apply hball
    exact Metric.closedBall_subset_ball (by nlinarith [hρ]) hw
  have hloc : LocallyLipschitzOn s f := by
    intro w hw
    obtain ⟨K, t, ht, hK⟩ := (hf w (hsub hw)).contDiffAt.exists_lipschitzOnWith
    refine ⟨K, s ∩ t, ?_, hK.mono Set.inter_subset_right⟩
    exact inter_mem_nhdsWithin _ ht
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hloc
  refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
  intro w hw w' hw'
  have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hK) w hw w' hw'
  have hnorm : ‖f w - f w'‖ ≤ (K : ℝ) * ‖w - w'‖ := by
    simpa only [dist_eq_norm] using hdist
  calc
    ‖f w - f w'‖ ≤ (K : ℝ) * ‖w - w'‖ := hnorm
    _ ≤ ((K : ℝ) + 1) * ‖w - w'‖ := by
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private theorem fast_analytic_bound_closedBall
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (f : ComplexSpace n → Y) (U : Set (ComplexSpace n))
    {c : ComplexSpace n} {r : ℝ}
    (hsub : Metric.closedBall c r ⊆ U) (hf : AnalyticOnNhd ℂ f U) :
    ∃ M : ℝ, ∀ w ∈ Metric.closedBall c r, ‖f w‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn
    (fun w hw => (hf w (hsub hw)).continuousAt.continuousWithinAt)
  exact ⟨M, hM⟩

private theorem fast_norm_exp_sub_one (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ * Real.exp ‖z‖ := by
  by_cases hz : ‖z‖ ≤ 1
  · calc
      ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := Complex.norm_exp_sub_one_le hz
      _ ≤ 2 * ‖z‖ * Real.exp ‖z‖ := by
        have he : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg _)
        nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * ‖z‖) (sub_nonneg.mpr he)]
  · have hz' : 1 < ‖z‖ := lt_of_not_ge hz
    have he : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg _)
    have hez : ‖Complex.exp z‖ ≤ Real.exp ‖z‖ := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr (Complex.re_le_norm z)
    calc
      ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ Real.exp ‖z‖ + 1 := add_le_add hez (by norm_num)
      _ ≤ 2 * ‖z‖ * Real.exp ‖z‖ := by
        calc
          Real.exp ‖z‖ + 1 ≤ 2 * Real.exp ‖z‖ := by linarith
          _ ≤ 2 * ‖z‖ * Real.exp ‖z‖ := by
            calc
              2 * Real.exp ‖z‖ ≤ (2 * ‖z‖) * Real.exp ‖z‖ :=
                mul_le_mul_of_nonneg_right (by nlinarith [hz']) (Real.exp_nonneg _)
              _ = 2 * ‖z‖ * Real.exp ‖z‖ := by ring

private theorem fast_flagFirstIndex_zero_of_lt {ν : Space m} {l : Fin m}
    (h : l.val < flagFirstIndex ν) : ν l = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l.val, l.isLt, hne⟩
  have hfind : flagFirstIndex ν = Nat.find hex := by
    simp only [flagFirstIndex, dif_pos hex]
  rw [hfind] at h
  exact Nat.find_min hex h ⟨l.isLt, hne⟩

private theorem fast_flagFirstIndex_lt_of_pos {ν : Space m}
    (hpos : 0 < exponentOfCoordinates m ν) : flagFirstIndex ν < m := by
  have hne : ν = 0 → False := by
    intro h0
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun l => h l.val l.isLt)
  have hfind : flagFirstIndex ν = Nat.find hex := by
    simp only [flagFirstIndex, dif_pos hex]
  rw [hfind]
  exact (Nat.find_spec hex).1

private theorem fast_flagShift_norm_le {E : FlagChartExtension D} (j : ℕ)
    (μ : Space m) (x : ComplexSpace (n + k)) {s : ℝ} (hs : 0 ≤ s)
    (hreal : ∀ l : Fin m, j ≤ l.val → |(flagScales E x l).re| ≤ s) :
    ‖flagShiftFrom E j μ x‖ ≤ Real.exp ((∑ l : Fin m, |μ l|) * s) := by
  rw [flagShiftFrom, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hRe : (-(∑ l : Fin m, if j ≤ l.val then
      (μ l : ℂ) * flagScales E x l else 0)).re =
      ∑ l : Fin m, if j ≤ l.val then -(μ l) * (flagScales E x l).re else 0 := by
    simp only [Complex.neg_re, Complex.re_sum]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    by_cases hjl : j ≤ l.val
    · simp [hjl, Complex.mul_re]
    · simp [hjl]
  rw [hRe]
  calc
    (∑ l : Fin m, if j ≤ l.val then -(μ l) * (flagScales E x l).re else 0) ≤
        ∑ l : Fin m, |μ l| * s := by
      apply Finset.sum_le_sum
      intro l hl
      by_cases hjl : j ≤ l.val
      · simp only [if_pos hjl]
        have hr := hreal l hjl
        calc
          -(μ l) * (flagScales E x l).re =
              -((μ l) * (flagScales E x l).re) := by ring
          _ ≤ |(μ l) * (flagScales E x l).re| := neg_le_abs _
          _ = |μ l| * |(flagScales E x l).re| := abs_mul _ _
          _ ≤ |μ l| * s := mul_le_mul_of_nonneg_left hr (abs_nonneg _)
      · simp only [if_neg hjl]
        positivity
    _ = (∑ l : Fin m, |μ l|) * s := by rw [Finset.sum_mul]

private theorem fast_coefficientPoint_lipschitz
    {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 0}
    {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖fastCoefficientPoint (fastChartData A) w - fastCoefficientPoint (fastChartData A) w'‖ ≤
            L * ‖w - w'‖ := by
  let Y := fastChartData A
  have hballj : ∀ j : Fin a,
      Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) ⊆ (Y.bounded j).domain := by
    intro j w hw
    have h := κ.ball_inside hw
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff] at h
    exact Set.mem_iInter.mp h.2 j
  choose Lj hLj using fun j : Fin a =>
    fast_analytic_lipschitz_closedBall
      (fun w => (Y.bounded j).value w) (Y.bounded j).domain
      (c := fun i => (b i : ℂ)) (ρ := κ.radius) κ.radius_pos (hballj j)
      (Y.bounded j).analytic
  let dir : Fin a → ((ℂ × ℂ) × MixedCoefficientPoint S) :=
    fun j => mixedDirection (C.layout (Pi.single j 1))
  let L : ℝ := ∑ j : Fin a, Lj j * ‖dir j‖
  have hL : 0 ≤ L := by
    dsimp [L]
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (hLj j).1 (norm_nonneg _)
  refine ⟨L, hL, ?_⟩
  intro w hw w' hw'
  let v : Fin a → ℂ := fun j => (Y.bounded j).value w
  let v' : Fin a → ℂ := fun j => (Y.bounded j).value w'
  have hlayout : mixedComplexLayout C v - mixedComplexLayout C v' =
      ∑ j : Fin a, (v j - v' j) • dir j := by
    simp only [mixedComplexLayout]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [dir, v, v']
    rw [← sub_smul]
  have hcoeff : ∀ j : Fin a, ‖v j - v' j‖ ≤ Lj j * ‖w - w'‖ := by
    intro j
    exact (hLj j).2 w hw w' hw'
  change ‖(mixedComplexLayout C v).2 - (mixedComplexLayout C v').2‖ ≤ _
  calc
    ‖(mixedComplexLayout C v).2 - (mixedComplexLayout C v').2‖ =
        ‖(mixedComplexLayout C v - mixedComplexLayout C v').2‖ := by simp
    _ ≤ ‖mixedComplexLayout C v - mixedComplexLayout C v'‖ := norm_snd_le _
    _ = ‖∑ j : Fin a, (v j - v' j) • dir j‖ := by rw [hlayout]
    _ ≤ ∑ j : Fin a, ‖(v j - v' j) • dir j‖ := norm_sum_le _ _
    _ = ∑ j : Fin a, ‖v j - v' j‖ * ‖dir j‖ := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [norm_smul]
    _ ≤ ∑ j : Fin a, (Lj j * ‖w - w'‖) * ‖dir j‖ := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right (hcoeff j) (norm_nonneg _)
    _ = L * ‖w - w'‖ := by
      change (∑ j : Fin a, (Lj j * ‖w - w'‖) * ‖dir j‖) =
        (∑ j : Fin a, Lj j * ‖dir j‖) * ‖w - w'‖
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring

set_option maxHeartbeats 10000000

/- Proof sketch. As `mixedLatePoint_motion` (`MixedLayers/Pending/MixedLatePointMotion.lean`) followed by the argument
part of `mixedPointAt_motion` (`MixedLayers/Pending/MixedPointAtMotion.lean`), with `ρ := κ.radius`,
`Y := fastChartData A`, `E := fastExtension D`, `B := smallBasePres g Y ν hν` and
`ball (complexify b) (4ρ) ⊆ Y.ordinaryDomain` (`κ.ball_inside`). The backgrounds `E.background · l`, the clock values
`(Y.clock i).value`, the bounded data `(Y.bounded i).value` (hence the coefficient point `fastCoefficientPoint Y`, a
fixed linear image `mixedComplexLayout C`) and the factors `fastSlotFactor g Y ω ν s` (`fastSlotFactor_analytic`) are
analytic on the `4ρ` ball, so bounded (`K`) and `L`-Lipschitz on `closedBall (complexify b) (2ρ)` (compactness,
`Convex.norm_image_sub_le_of_norm_fderiv_le`). With `Sc := ∑ i, ∑ l, |F.coefficient i l|` and
`C₀ := max 1 (max (L + 1) (4 * (1 + Sc) * (L + 1)) + 2 / ρ + 1)`, `‖x - x₀‖ < ε / (C₀ W)^(m+1) ≤ ρ / 2` puts the ordinary
part in the `3ρ/2` ball, moves the data by `≤ L ‖x - x₀‖ ≤ ε`, and `flagScaleVector_perturb` moves the scales from node
`j` on by `≤ ε ≤ 1`, so their real parts stay `≤ s + 1`. A non-early argument has `flagFirstIndex (B.exponent t) ≥ j`,
so its shift `flagShiftFrom E 0` only involves scales from `j` on (`Nat.find_min'`); with `nν t := ∑ l, |B.exponent t l|`,
`|e^a - e^b| ≤ |a - b| e^{max}` gives the argument motion `≤ ε κ₁ e^{c₁ s}` with `c₁ := max_t nν t`,
`κ₁ := (1 + max_t nν t) * e^{2 max_t nν t} * (K + 1)`.
-/
/-- On complex balls of radius `ε (C₀ W)^{-(m+1)}` about a point whose ordinary part lies in the inner chart ball and
whose scales from node `j` on are bounded by `W` and have real parts of modulus at most `s`: the ordinary part stays in
the chart data and the `3/2` ball, the endpoint amplitudes, state and parameter of the coefficient point move by at most
`ε`, the real parts of the scales from `j` on stay below `s + 1`, the factors are bounded by `K`, and the arguments that
are not extracted at `j` move by at most `ε κ₁ exp (c₁ s)`. Source: `08-mixed.tex:438–517,1138–1225`. -/
theorem smallPoint_motion {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ C₀ K κ₁ c₁ : ℝ, 1 ≤ C₀ ∧ 1 ≤ K ∧ 0 < κ₁ ∧ 0 ≤ c₁ ∧
      ∀ (j : ℕ) (W s ε : ℝ), 1 ≤ W → 0 ≤ s → 0 < ε → ε ≤ 1 →
      ∀ x₀ x : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius →
        (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
        (∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x₀ l).re| ≤ s) →
        ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) →
        complexOrdinaryPart x ∈ (fastChartData A).ordinaryDomain ∧
        complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * κ.radius) ∧
        ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)) -
          fastAmplitudes (fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x₀))‖ ≤ ε ∧
        ‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).2.2.1 -
          (fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x₀)).2.2.1‖ ≤ ε ∧
        ‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).2.2.2 -
          (fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x₀)).2.2.2‖ ≤ ε ∧
        (∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x l).re| ≤ s + 1) ∧
        (∀ t, ‖(smallBasePres g (fastChartData A) ν hν).factor t
          (complexOrdinaryPart x)‖ ≤ K) ∧
        ∀ t, ¬ (smallBasePres g (fastChartData A) ν hν).Early j t →
          ‖(smallBasePres g (fastChartData A) ν hν).argument t x -
            (smallBasePres g (fastChartData A) ν hν).argument t x₀‖ ≤
              ε * κ₁ * Real.exp (c₁ * s) := by
  classical
  let Y := fastChartData A
  let E := fastExtension D
  let P := smallBasePres g Y ν hν
  let c : ComplexSpace n := fun i => (b i : ℂ)
  have hBallE : Metric.ball c (4 * κ.radius) ⊆ E.domain := by
    intro w hw
    have h := κ.ball_inside hw
    exact h.1.1.1
  have hBallClock : ∀ i : Fin 2,
      Metric.ball c (4 * κ.radius) ⊆ (Y.clock i).domain := by
    intro i w hw
    have h := κ.ball_inside hw
    fin_cases i
    · exact h.1.1.2
    · exact h.1.2
  choose Lb hLb using fun l : Fin m =>
    fast_analytic_lipschitz_closedBall
      (fun w => E.background w l) E.domain (c := c) (ρ := κ.radius)
      κ.radius_pos hBallE (E.background_analytic l)
  choose Lc hLc using fun i : Fin 2 =>
    fast_analytic_lipschitz_closedBall
      (fun w => (Y.clock i).value w) (Y.clock i).domain (c := c) (ρ := κ.radius)
      κ.radius_pos (hBallClock i) (Y.clock i).analytic
  choose Lf hLf using fun t : Fin P.count =>
    fast_analytic_lipschitz_closedBall (P.factor t) Y.ordinaryDomain
      (c := c) (ρ := κ.radius) κ.radius_pos κ.ball_inside (P.factor_analytic t)
  obtain ⟨Lp, hLp0, hLp⟩ := fast_coefficientPoint_lipschitz (A := A) (g := g) κ
  have hLb0 : ∀ l : Fin m, 0 ≤ Lb l := fun l => (hLb l).1
  have hLc0 : ∀ i : Fin 2, 0 ≤ Lc i := fun i => (hLc i).1
  have hLf0 : ∀ t : Fin P.count, 0 ≤ Lf t := fun t => (hLf t).1
  let L : ℝ := 1 + (∑ l : Fin m, Lb l) + (∑ i : Fin 2, Lc i) +
    (∑ t : Fin P.count, Lf t) + Lp
  have hsumB0 : 0 ≤ ∑ l : Fin m, Lb l := Finset.sum_nonneg fun l _ => hLb0 l
  have hsumC0 : 0 ≤ ∑ i : Fin 2, Lc i := Finset.sum_nonneg fun i _ => hLc0 i
  have hsumF0 : 0 ≤ ∑ t : Fin P.count, Lf t := Finset.sum_nonneg fun t _ => hLf0 t
  have hL0 : 0 ≤ L := by dsimp [L]; linarith [hsumB0, hsumC0, hsumF0, hLp0]
  have hLone : 1 ≤ L := by dsimp [L]; linarith [hsumB0, hsumC0, hsumF0, hLp0]
  have hLbL : ∀ l : Fin m, Lb l ≤ L := by
    intro l
    have hs := Finset.single_le_sum (f := Lb) (fun q _ => hLb0 q) (Finset.mem_univ l)
    dsimp [L]
    linarith [hs, hsumC0, hsumF0, hLp0]
  have hLcL : ∀ i : Fin 2, Lc i ≤ L := by
    intro i
    have hs := Finset.single_le_sum (f := Lc) (fun q _ => hLc0 q) (Finset.mem_univ i)
    dsimp [L]
    linarith [hs, hsumB0, hsumF0, hLp0]
  have hLfL : ∀ t : Fin P.count, Lf t ≤ L := by
    intro t
    have hs := Finset.single_le_sum (f := Lf) (fun q _ => hLf0 q) (Finset.mem_univ t)
    dsimp [L]
    linarith [hs, hsumB0, hsumC0, hLp0]
  have hLpL : Lp ≤ L := by dsimp [L]; linarith [hsumB0, hsumC0, hsumF0]
  let Sc : ℝ := ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|
  have hSc : 0 ≤ Sc := by dsimp [Sc]; positivity
  let T : ℝ := 4 * (1 + Sc)
  have hT : 1 ≤ T := by dsimp [T]; nlinarith [hSc]
  let C₀ : ℝ := 1 + L + T + 2 / κ.radius
  have hC₀ : 1 ≤ C₀ := by
    dsimp [C₀]
    have hrad : 0 < 2 / κ.radius := div_pos (by norm_num) κ.radius_pos
    linarith [hLone, hT]
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le (by norm_num) hC₀
  have hC₀L : L + 1 ≤ C₀ := by
    dsimp [C₀]
    have : 0 ≤ 2 / κ.radius := div_nonneg (by norm_num) κ.radius_pos.le
    linarith [hT]
  have hC₀T : T ≤ C₀ := by
    dsimp [C₀]
    have : 0 ≤ 1 + L := by linarith [hL0]
    have : 0 ≤ 2 / κ.radius := div_nonneg (by norm_num) κ.radius_pos.le
    linarith
  have hC₀ρ : 2 / κ.radius ≤ C₀ := by
    dsimp [C₀]
    have : 0 ≤ 1 + L + T := by linarith [hL0, hT]
    linarith
  let rowNorm : Fin P.count → ℝ := fun t => ∑ l : Fin m, |P.exponent t l|
  let c₁ : ℝ := ∑ t : Fin P.count, rowNorm t
  have hc₁ : 0 ≤ c₁ := by
    dsimp [c₁, rowNorm]
    positivity
  have hrow : ∀ t : Fin P.count, rowNorm t ≤ c₁ := by
    intro t
    dsimp [c₁]
    exact Finset.single_le_sum (f := rowNorm) (fun q _ => by
      dsimp [rowNorm]
      positivity) (Finset.mem_univ t)
  have hclosed : Metric.closedBall c (2 * κ.radius) ⊆ Y.ordinaryDomain := by
    intro w hw
    apply κ.ball_inside
    exact Metric.closedBall_subset_ball (by nlinarith [κ.radius_pos]) hw
  choose Bt hBt using fun t : Fin P.count =>
    fast_analytic_bound_closedBall (P.factor t) Y.ordinaryDomain hclosed (P.factor_analytic t)
  let K₀ : ℝ := 1 + ∑ t : Fin P.count, |Bt t|
  have hK : 1 ≤ K₀ := by
    dsimp [K₀]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => abs_nonneg (Bt t))
  have hKfactor : ∀ w ∈ Metric.closedBall c (2 * κ.radius), ∀ t : Fin P.count,
      ‖P.factor t w‖ ≤ K₀ := by
    intro w hw t
    have hs := Finset.single_le_sum (f := fun q : Fin P.count => |Bt q|)
      (fun q _ => abs_nonneg _) (Finset.mem_univ t)
    calc
      ‖P.factor t w‖ ≤ Bt t := hBt t w hw
      _ ≤ |Bt t| := le_abs_self _
      _ ≤ ∑ q : Fin P.count, |Bt q| := hs
      _ ≤ K₀ := by dsimp [K₀]; linarith
  let κ₁ : ℝ := 4 * (1 + c₁) * Real.exp (2 * c₁) * (K₀ + 1)
  have hκ₁ : 0 < κ₁ := by dsimp [κ₁]; positivity
  have hκ₁arg : 2 * c₁ * Real.exp c₁ * K₀ + 1 ≤ κ₁ := by
    have hexp : Real.exp c₁ ≤ Real.exp (2 * c₁) :=
      Real.exp_le_exp.mpr (by nlinarith [hc₁])
    have hfirst : 2 * c₁ * Real.exp c₁ * K₀ ≤
        2 * (1 + c₁) * Real.exp (2 * c₁) * (K₀ + 1) := by
      calc
        2 * c₁ * Real.exp c₁ * K₀ ≤
            2 * (1 + c₁) * Real.exp (2 * c₁) * K₀ := by
          gcongr <;> linarith [hc₁, hexp]
        _ ≤ 2 * (1 + c₁) * Real.exp (2 * c₁) * (K₀ + 1) := by
          gcongr <;> linarith [hK]
    have hone : 1 ≤ 2 * (1 + c₁) * Real.exp (2 * c₁) * (K₀ + 1) := by
      have h₁ : 1 ≤ 1 + c₁ := by linarith [hc₁]
      have h₂ : 1 ≤ Real.exp (2 * c₁) := Real.one_le_exp (by nlinarith [hc₁])
      have h₃ : 1 ≤ K₀ + 1 := by linarith [hK]
      have ha : 1 ≤ 2 * (1 + c₁) := by nlinarith [h₁]
      have hb : 2 * (1 + c₁) ≤ 2 * (1 + c₁) * Real.exp (2 * c₁) := by
        nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * (1 + c₁))
          (sub_nonneg.mpr h₂)]
      have hc : 2 * (1 + c₁) * Real.exp (2 * c₁) ≤
          2 * (1 + c₁) * Real.exp (2 * c₁) * (K₀ + 1) := by
        nlinarith [mul_nonneg (by positivity :
          0 ≤ 2 * (1 + c₁) * Real.exp (2 * c₁)) (sub_nonneg.mpr h₃)]
      exact le_trans (le_trans ha hb) hc
    dsimp [κ₁]
    linarith
  refine ⟨C₀, K₀, κ₁, c₁, hC₀, hK, hκ₁, hc₁, ?_⟩
  intro j W s ε hW hs hε hεle x₀ x hx₀ hW0 hs0 hclose
  let w₀ := complexOrdinaryPart x₀
  let w := complexOrdinaryPart x
  let den : ℝ := (C₀ * W) ^ (m + 1)
  have hbase : 1 ≤ C₀ * W := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ C₀ * W := mul_le_mul hC₀ hW (by norm_num) (by linarith [hC₀])
  have hC₀W : C₀ ≤ C₀ * W := by
    calc
      C₀ = C₀ * 1 := by ring
      _ ≤ C₀ * W := mul_le_mul_of_nonneg_left hW (le_of_lt hC₀pos)
  have hpow : 1 ≤ (C₀ * W) ^ m := one_le_pow₀ hbase
  have hdenC₀ : C₀ ≤ den := by
    dsimp [den]
    rw [pow_succ]
    calc
      C₀ ≤ C₀ * W := hC₀W
      _ = (C₀ * W) * 1 := by ring
      _ ≤ (C₀ * W) * (C₀ * W) ^ m :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (C₀ * W) ^ m * (C₀ * W) := by ring
  have hdenpos : 0 < den := by
    dsimp [den]
    exact pow_pos (lt_of_lt_of_le (by norm_num) hbase) _
  have hrad : ε / den ≤ ε / C₀ :=
    div_le_div_of_nonneg_left hε.le hC₀pos hdenC₀
  have hdistx : ‖x - x₀‖ < ε / C₀ := lt_of_lt_of_le hclose hrad
  have hordnorm : ‖w - w₀‖ ≤ ‖x - x₀‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro q
    simpa [w, w₀, complexOrdinaryPart] using
      (norm_le_pi_norm (x - x₀) (Fin.castAdd k q))
  have hordsmall : ‖w - w₀‖ < ε / C₀ := lt_of_le_of_lt hordnorm hdistx
  have hInv : 1 / C₀ ≤ κ.radius / 2 := by
    rw [div_le_div_iff₀ hC₀pos (by norm_num)]
    have hmul : 2 ≤ C₀ * κ.radius := (div_le_iff₀ κ.radius_pos).mp hC₀ρ
    nlinarith [hmul]
  have hεC₀ : ε / C₀ ≤ κ.radius / 2 := by
    calc
      ε / C₀ ≤ 1 / C₀ := div_le_div_of_nonneg_right hεle hC₀pos.le
      _ ≤ κ.radius / 2 := hInv
  have hx₀center : dist c w₀ < κ.radius := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hx₀
  have hx₀center' : dist w₀ c < κ.radius := by
    rw [dist_comm]
    exact hx₀center
  have hwdist : dist w₀ w < ε / C₀ := by
    rw [dist_comm, dist_eq_norm]
    exact hordsmall
  have hwdist' : dist w w₀ < ε / C₀ := by rw [dist_comm]; exact hwdist
  have hx₀ball2 : w₀ ∈ Metric.closedBall c (2 * κ.radius) := by
    apply Metric.ball_subset_closedBall
    exact Metric.ball_subset_ball (by nlinarith [κ.radius_pos]) hx₀
  have hball15 : w ∈ Metric.ball c (3 / 2 * κ.radius) := by
    apply Metric.mem_ball.mpr
    calc
      dist w c ≤ dist w w₀ + dist w₀ c := dist_triangle _ _ _
      _ < ε / C₀ + κ.radius := add_lt_add hwdist' hx₀center'
      _ ≤ 3 / 2 * κ.radius := by nlinarith [hεC₀]
  have hwclosed2 : w ∈ Metric.closedBall c (2 * κ.radius) := by
    apply Metric.ball_subset_closedBall
    exact Metric.ball_subset_ball (by nlinarith [κ.radius_pos]) hball15
  have hw4 : w ∈ Metric.ball c (4 * κ.radius) :=
    Metric.ball_subset_ball (by nlinarith [κ.radius_pos]) hball15
  have hwDomain : w ∈ Y.ordinaryDomain := κ.ball_inside hw4
  have hpoint :
      ‖fastCoefficientPoint Y w - fastCoefficientPoint Y w₀‖ ≤ ε := by
    have hLpC₀ : Lp ≤ C₀ := le_trans hLpL (by linarith [hC₀L])
    have hfrac : Lp / C₀ ≤ 1 := (div_le_one₀ hC₀pos).2 hLpC₀
    calc
      ‖fastCoefficientPoint Y w - fastCoefficientPoint Y w₀‖ ≤ Lp * ‖w - w₀‖ :=
        hLp w hwclosed2 w₀ hx₀ball2
      _ ≤ Lp * (ε / C₀) := mul_le_mul_of_nonneg_left (le_of_lt hordsmall) hLp0
      _ = ε * (Lp / C₀) := by ring
      _ ≤ ε := by
        calc ε * (Lp / C₀) ≤ ε * 1 := mul_le_mul_of_nonneg_left hfrac hε.le
          _ = ε := by ring
  have hAmplitude :
      ‖fastAmplitudes (fastCoefficientPoint Y w) -
        fastAmplitudes (fastCoefficientPoint Y w₀)‖ ≤ ε := by
    let p := fastCoefficientPoint Y w
    let p₀ := fastCoefficientPoint Y w₀
    have hcoord : ∀ i : Fin (S.left.count + S.right.count),
        ‖(fastAmplitudes p - fastAmplitudes p₀) i‖ ≤ ‖p - p₀‖ := by
      intro i
      refine Fin.addCases (motive := fun i =>
        ‖(fastAmplitudes p - fastAmplitudes p₀) i‖ ≤ ‖p - p₀‖) ?_ ?_ i
      · intro i
        simp only [fastAmplitudes, Fin.append_left, Pi.sub_apply]
        calc
          ‖p.1 i - p₀.1 i‖ ≤ ‖p.1 - p₀.1‖ := by
            simpa only [Pi.sub_apply] using (norm_le_pi_norm (p.1 - p₀.1) i)
          _ ≤ ‖p - p₀‖ := by
            simpa only [Prod.fst_sub] using (norm_fst_le (p - p₀))
      · intro i
        simp only [fastAmplitudes, Fin.append_right, Pi.sub_apply]
        calc
          ‖p.2.1 i - p₀.2.1 i‖ ≤ ‖p.2.1 - p₀.2.1‖ := by
            simpa only [Pi.sub_apply] using (norm_le_pi_norm (p.2.1 - p₀.2.1) i)
          _ ≤ ‖p.2 - p₀.2‖ := by
            simpa only [Prod.fst_sub] using (norm_fst_le (p.2 - p₀.2))
          _ ≤ ‖p - p₀‖ := by
            simpa only [Prod.snd_sub] using (norm_snd_le (p - p₀))
    have hpi : ‖fastAmplitudes p - fastAmplitudes p₀‖ ≤ ‖p - p₀‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro i
      exact hcoord i
    calc
      ‖fastAmplitudes p - fastAmplitudes p₀‖ ≤ ‖p - p₀‖ := hpi
      _ ≤ ε := by simpa [p, p₀] using hpoint
  have hState :
      ‖(fastCoefficientPoint Y w).2.2.1 - (fastCoefficientPoint Y w₀).2.2.1‖ ≤ ε := by
    let p := fastCoefficientPoint Y w
    let p₀ := fastCoefficientPoint Y w₀
    have hproj : ‖p.2.2.1 - p₀.2.2.1‖ ≤ ‖p - p₀‖ := by
      calc
        ‖p.2.2.1 - p₀.2.2.1‖ = ‖(p - p₀).2.2.1‖ := by simp
        _ ≤ ‖(p - p₀).2.2‖ := norm_fst_le _
        _ ≤ ‖(p - p₀).2‖ := norm_snd_le _
        _ ≤ ‖p - p₀‖ := norm_snd_le _
    exact hproj.trans (by simpa [p, p₀] using hpoint)
  have hParameter :
      ‖(fastCoefficientPoint Y w).2.2.2 - (fastCoefficientPoint Y w₀).2.2.2‖ ≤ ε := by
    let p := fastCoefficientPoint Y w
    let p₀ := fastCoefficientPoint Y w₀
    have hproj : ‖p.2.2.2 - p₀.2.2.2‖ ≤ ‖p - p₀‖ := by
      calc
        ‖p.2.2.2 - p₀.2.2.2‖ = ‖(p - p₀).2.2.2‖ := by simp
        _ ≤ ‖(p - p₀).2.2‖ := norm_snd_le _
        _ ≤ ‖(p - p₀).2‖ := norm_snd_le _
        _ ≤ ‖p - p₀‖ := norm_snd_le _
    exact hproj.trans (by simpa [p, p₀] using hpoint)
  have hScaleMove : ∀ l : Fin m, j ≤ l.val →
      ‖flagScales E x l - flagScales E x₀ l‖ ≤ ε := by
    intro l hjl
    let jf : Fin m := ⟨j, by omega⟩
    have hZ : ∀ q : Fin m, jf ≤ q → ‖flagScales E x₀ q‖ ≤ W := by
      intro q hjq
      have hval : j ≤ q.val := by exact Fin.le_def.mp hjq
      simpa [flagScales, E] using hW0 q hval
    have hB : ∀ q : Fin m, ‖E.background w q - E.background w₀ q‖ ≤
        (L + 1) * ‖x - x₀‖ := by
      intro q
      calc
        ‖E.background w q - E.background w₀ q‖ ≤ Lb q * ‖w - w₀‖ :=
          (hLb q).2 w hwclosed2 w₀ hx₀ball2
        _ ≤ L * ‖x - x₀‖ := by
          exact mul_le_mul (hLbL q) hordnorm (norm_nonneg _) hL0
        _ ≤ (L + 1) * ‖x - x₀‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hX : ∀ q : Fin k, jf ≤ F.freeNode q →
        ‖complexFreePart x q - complexFreePart x₀ q‖ ≤ (L + 1) * ‖x - x₀‖ := by
      intro q _
      have hcoord : ‖complexFreePart x q - complexFreePart x₀ q‖ ≤ ‖x - x₀‖ := by
        simpa [complexFreePart] using (norm_le_pi_norm (x - x₀) (Fin.natAdd n q))
      have hOne : 1 ≤ L + 1 := by linarith [hL0]
      calc
        ‖complexFreePart x q - complexFreePart x₀ q‖ ≤ ‖x - x₀‖ := hcoord
        _ ≤ (L + 1) * ‖x - x₀‖ :=
          calc
            ‖x - x₀‖ = 1 * ‖x - x₀‖ := by ring
            _ ≤ (L + 1) * ‖x - x₀‖ :=
              mul_le_mul_of_nonneg_right hOne (norm_nonneg _)
    have hdelta : 0 ≤ (L + 1) * ‖x - x₀‖ := by positivity
    have hWnonneg : 0 ≤ W := by linarith [hW]
    have hTW : T * W ≤ C₀ * W := mul_le_mul_of_nonneg_right hC₀T hWnonneg
    have hpowTW : (T * W) ^ m ≤ (C₀ * W) ^ m :=
      pow_le_pow_left₀ (by positivity) hTW m
    have hbudget0 : (L + 1) * (T * W) ^ m ≤ den := by
      dsimp [den]
      rw [pow_succ]
      have hLplusC0 : L + 1 ≤ C₀ := hC₀L
      calc
        (L + 1) * (T * W) ^ m ≤ C₀ * (C₀ * W) ^ m :=
          mul_le_mul hLplusC0 hpowTW (pow_nonneg (by positivity) m) (by positivity)
        _ ≤ (C₀ * W) * (C₀ * W) ^ m :=
          mul_le_mul_of_nonneg_right hC₀W (by positivity)
        _ = (C₀ * W) ^ m * (C₀ * W) := by ring
    have hfrac : ((L + 1) * (T * W) ^ m) / den ≤ 1 :=
      (div_le_one₀ hdenpos).2 hbudget0
    have hscaleBudget : (L + 1) * ‖x - x₀‖ * (T * W) ^ m ≤ ε := by
      calc
        (L + 1) * ‖x - x₀‖ * (T * W) ^ m ≤
            ((L + 1) * (ε / den)) * (T * W) ^ m := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_of_lt hclose) (by linarith [hL0]))
                (pow_nonneg (by positivity) _)
        _ = ε * (((L + 1) * (T * W) ^ m) / den) := by ring
        _ ≤ ε := by
          calc
            ε * (((L + 1) * (T * W) ^ m) / den) ≤ ε * 1 :=
              mul_le_mul_of_nonneg_left hfrac hε.le
            _ = ε := by ring
    have hsmall : (L + 1) * ‖x - x₀‖ * (T * W) ^ m ≤ 1 :=
      hscaleBudget.trans hεle
    have hpert := flagScaleVector_perturb F jf hW hdelta hZ hB hX (by
      simpa [T, Sc] using hsmall)
    have hpertl := hpert l (Fin.le_def.mpr hjl)
    have hscale : ‖flagScales E x l - flagScales E x₀ l‖ ≤
        (L + 1) * ‖x - x₀‖ * (T * W) ^ m := by
      simpa [flagScales, E] using hpertl
    exact hscale.trans hscaleBudget
  have hScaleReal : ∀ l : Fin m, j ≤ l.val →
      |(flagScales E x l).re| ≤ s + 1 := by
    intro l hjl
    have hmove := hScaleMove l hjl
    calc
      |(flagScales E x l).re| =
          |((flagScales E x l - flagScales E x₀ l).re) + (flagScales E x₀ l).re| := by
            congr 1
            rw [Complex.sub_re]
            ring
      _ ≤ |(flagScales E x l - flagScales E x₀ l).re| +
            |(flagScales E x₀ l).re| := abs_add_le _ _
      _ ≤ ‖flagScales E x l - flagScales E x₀ l‖ + s :=
        add_le_add (Complex.abs_re_le_norm _) (hs0 l hjl)
      _ ≤ ε + s := add_le_add hmove (le_refl s)
      _ ≤ s + 1 := by linarith [hεle]
  have hFactorMove : ∀ t : Fin P.count,
      ‖P.factor t w - P.factor t w₀‖ ≤ ε := by
    intro t
    have hLfC₀ : Lf t ≤ C₀ := le_trans (hLfL t) (by linarith [hC₀L])
    have hfrac : Lf t / C₀ ≤ 1 := (div_le_one₀ hC₀pos).2 hLfC₀
    calc
      ‖P.factor t w - P.factor t w₀‖ ≤ Lf t * ‖w - w₀‖ :=
        (hLf t).2 w hwclosed2 w₀ hx₀ball2
      _ ≤ Lf t * (ε / C₀) := mul_le_mul_of_nonneg_left (le_of_lt hordsmall) (hLf0 t)
      _ = ε * (Lf t / C₀) := by ring
      _ ≤ ε := by
        calc ε * (Lf t / C₀) ≤ ε * 1 := mul_le_mul_of_nonneg_left hfrac hε.le
          _ = ε := by ring
  have hFactorBound : ∀ t : Fin P.count, ‖P.factor t w‖ ≤ K₀ :=
    fun t => hKfactor w hwclosed2 t
  refine ⟨hwDomain, hball15, hAmplitude, hState, hParameter, hScaleReal,
    hFactorBound, ?_⟩
  intro t hnotEarly
  change ¬ flagFirstIndex (P.exponent t) < j at hnotEarly
  have hfirst : j ≤ flagFirstIndex (P.exponent t) := Nat.le_of_not_gt hnotEarly
  have hfirstlt : flagFirstIndex (P.exponent t) < m :=
    fast_flagFirstIndex_lt_of_pos (P.exponent_positive t)
  have hzero : ∀ l : Fin m, l.val < j → P.exponent t l = 0 := by
    intro l hl
    exact fast_flagFirstIndex_zero_of_lt (lt_of_lt_of_le hl hfirst)
  have hshiftEq : ∀ y : ComplexSpace (n + k),
      flagShiftFrom E 0 (P.exponent t) y = flagShiftFrom E j (P.exponent t) y := by
    intro y
    unfold flagShiftFrom
    apply congrArg Complex.exp
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro l hl
    by_cases hjl : j ≤ l.val
    · simp [hjl]
    · have hz := hzero l (Nat.lt_of_not_ge hjl)
      simp [hjl, hz]
  let Δ : ℂ := ∑ l : Fin m, if j ≤ l.val then
    (P.exponent t l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0
  have hΔ : ‖Δ‖ ≤ c₁ * ε := by
    have hsum : ‖Δ‖ ≤ (∑ l : Fin m, |P.exponent t l|) * ε := by
      dsimp [Δ]
      calc
        ‖∑ l : Fin m, if j ≤ l.val then
            (P.exponent t l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0‖ ≤
            ∑ l : Fin m, ‖if j ≤ l.val then
              (P.exponent t l : ℂ) * (flagScales E x l - flagScales E x₀ l) else 0‖ :=
                norm_sum_le _ _
        _ ≤ ∑ l : Fin m, |P.exponent t l| * ε := by
          apply Finset.sum_le_sum
          intro l hl
          by_cases hjl : j ≤ l.val
          · simp only [if_pos hjl]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hScaleMove l hjl) (abs_nonneg _)
          · simp only [if_neg hjl]
            simp only [norm_zero]
            exact mul_nonneg (abs_nonneg _) hε.le
        _ = (∑ l : Fin m, |P.exponent t l|) * ε := by rw [Finset.sum_mul]
    calc
      ‖Δ‖ ≤ (∑ l : Fin m, |P.exponent t l|) * ε := hsum
      _ ≤ c₁ * ε := mul_le_mul_of_nonneg_right (hrow t) hε.le
  let V : ComplexSpace (n + k) → ℂ := fun y =>
    ∑ l : Fin m, if j ≤ l.val then
      (P.exponent t l : ℂ) * flagScales E y l else 0
  have hV : V x = V x₀ + Δ := by
    dsimp [V, Δ]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    by_cases hjl : j ≤ l.val
    · simp only [if_pos hjl]
      ring
    · simp only [if_neg hjl]
      ring
  have hshiftExp : flagShiftFrom E j (P.exponent t) x =
      flagShiftFrom E j (P.exponent t) x₀ * Complex.exp (-Δ) := by
    change Complex.exp (-V x) = Complex.exp (-V x₀) * Complex.exp (-Δ)
    rw [hV, show -(V x₀ + Δ) = -V x₀ + -Δ by ring, Complex.exp_add]
  have hshiftDiffEq :
      ‖flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀‖ =
        ‖flagShiftFrom E j (P.exponent t) x₀‖ * ‖Complex.exp (-Δ) - 1‖ := by
    have hdiff : flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀ =
        flagShiftFrom E j (P.exponent t) x₀ * (Complex.exp (-Δ) - 1) := by
      rw [hshiftExp]
      ring
    rw [hdiff, norm_mul]
  have hshift0 : ‖flagShiftFrom E j (P.exponent t) x₀‖ ≤ Real.exp (c₁ * s) := by
    calc
      ‖flagShiftFrom E j (P.exponent t) x₀‖ ≤
          Real.exp ((∑ l : Fin m, |P.exponent t l|) * s) :=
        fast_flagShift_norm_le (E := E) j (P.exponent t) x₀ hs
          (fun l hl => hs0 l (by omega))
      _ ≤ Real.exp (c₁ * s) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (hrow t) hs)
  have hExpΔ : ‖Complex.exp (-Δ) - 1‖ ≤ 2 * c₁ * ε * Real.exp c₁ := by
    have hglob := fast_norm_exp_sub_one (-Δ)
    have hεc₁ : c₁ * ε ≤ c₁ := by nlinarith [hc₁, hεle]
    calc
      ‖Complex.exp (-Δ) - 1‖ ≤ 2 * ‖Δ‖ * Real.exp ‖Δ‖ := by
        simpa only [norm_neg] using hglob
      _ ≤ 2 * (c₁ * ε) * Real.exp (c₁ * ε) := by
        have hfirst : 2 * ‖Δ‖ * Real.exp ‖Δ‖ ≤
            2 * (c₁ * ε) * Real.exp ‖Δ‖ := by gcongr
        have hsecond : 2 * (c₁ * ε) * Real.exp ‖Δ‖ ≤
            2 * (c₁ * ε) * Real.exp (c₁ * ε) := by
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr hΔ) (by positivity)
        exact le_trans hfirst hsecond
      _ ≤ 2 * c₁ * ε * Real.exp c₁ := by
        have hexp := Real.exp_le_exp.mpr hεc₁
        calc
          2 * (c₁ * ε) * Real.exp (c₁ * ε) ≤
              2 * (c₁ * ε) * Real.exp c₁ :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = 2 * c₁ * ε * Real.exp c₁ := by ring
  have hshiftDiff :
      ‖flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀‖ ≤
        ε * (2 * c₁ * Real.exp c₁) * Real.exp (c₁ * s) := by
    rw [hshiftDiffEq]
    calc
      ‖flagShiftFrom E j (P.exponent t) x₀‖ * ‖Complex.exp (-Δ) - 1‖ ≤
          Real.exp (c₁ * s) * (2 * c₁ * ε * Real.exp c₁) :=
        mul_le_mul hshift0 hExpΔ (norm_nonneg _) (by positivity)
      _ = ε * (2 * c₁ * Real.exp c₁) * Real.exp (c₁ * s) := by ring
  have hargIdentity : P.argument t x - P.argument t x₀ =
      (flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀) *
        P.factor t w + flagShiftFrom E j (P.exponent t) x₀ * (P.factor t w - P.factor t w₀) := by
    change flagShiftFrom E 0 (P.exponent t) x * P.factor t w -
      flagShiftFrom E 0 (P.exponent t) x₀ * P.factor t w₀ = _
    rw [hshiftEq x, hshiftEq x₀]
    ring
  have hargbound : ‖P.argument t x - P.argument t x₀‖ ≤
      ε * (2 * c₁ * Real.exp c₁) * Real.exp (c₁ * s) * K₀ +
        Real.exp (c₁ * s) * ε := by
    rw [hargIdentity]
    calc
      ‖(flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀) *
          P.factor t w + flagShiftFrom E j (P.exponent t) x₀ *
            (P.factor t w - P.factor t w₀)‖ ≤
          ‖(flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀) *
            P.factor t w‖ +
          ‖flagShiftFrom E j (P.exponent t) x₀ * (P.factor t w - P.factor t w₀)‖ :=
            norm_add_le _ _
      _ = ‖flagShiftFrom E j (P.exponent t) x - flagShiftFrom E j (P.exponent t) x₀‖ *
            ‖P.factor t w‖ + ‖flagShiftFrom E j (P.exponent t) x₀‖ *
              ‖P.factor t w - P.factor t w₀‖ := by simp [norm_mul]
      _ ≤ ε * (2 * c₁ * Real.exp c₁) * Real.exp (c₁ * s) * K₀ +
            Real.exp (c₁ * s) * ε := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (by
                simpa [mul_assoc, mul_left_comm, mul_comm] using hshiftDiff)
              (hFactorBound t) (norm_nonneg _) (by positivity)
          · exact mul_le_mul hshift0 (hFactorMove t) (norm_nonneg _) (by positivity)
  calc
    ‖P.argument t x - P.argument t x₀‖ ≤
        ε * (2 * c₁ * Real.exp c₁) * Real.exp (c₁ * s) * K₀ +
          Real.exp (c₁ * s) * ε := hargbound
    _ = ε * Real.exp (c₁ * s) * (2 * c₁ * Real.exp c₁ * K₀ + 1) := by ring
    _ ≤ ε * Real.exp (c₁ * s) * κ₁ := by
      exact mul_le_mul_of_nonneg_left hκ₁arg
        (mul_nonneg hε.le (Real.exp_nonneg _))
    _ = ε * κ₁ * Real.exp (c₁ * s) := by ring


private theorem fastBackground_lipschitz {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) (l : Fin m) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖(fastExtension D).background w l - (fastExtension D).background w' l‖ ≤
            L * ‖w - w'‖ := by
  let E := fastExtension D
  let s := Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius)
  have hs : IsCompact s := isCompact_closedBall _ _
  have hsub : s ⊆ E.domain := by
    intro w hw
    have hw4 : w ∈ Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) :=
      Metric.closedBall_subset_ball (by linarith [κ.radius_pos]) hw
    have h := κ.ball_inside hw4
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff] at h
    exact h.1.1.1
  have hloc : LocallyLipschitzOn s (fun w => E.background w l) := by
    intro w hw
    obtain ⟨K, t, ht, hK⟩ := (E.background_analytic l w (hsub hw)).contDiffAt.exists_lipschitzOnWith
    refine ⟨K, s ∩ t, ?_, hK.mono Set.inter_subset_right⟩
    exact inter_mem_nhdsWithin _ ht
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hloc
  refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
  intro w hw w' hw'
  have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hK) w hw w' hw'
  have hnorm : ‖E.background w l - E.background w' l‖ ≤ (K : ℝ) * ‖w - w'‖ := by
    simpa only [dist_eq_norm] using hdist
  calc
    ‖E.background w l - E.background w' l‖ ≤ (K : ℝ) * ‖w - w'‖ := hnorm
    _ ≤ ((K : ℝ) + 1) * ‖w - w'‖ := by
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private theorem smallInverseArgument_exp {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν)
    (x : ComplexSpace (n + k)) :
    (smallBasePres g (fastChartData A) ν hν).argument
        (fastPoleRatio g (fastExtension D)).inverseSlot x =
      Complex.exp (-(∑ l, (F.coefficient g.ratioNode l : ℂ) *
        flagScales (fastExtension D) x l +
        (fastExtension D).background (complexOrdinaryPart x) g.ratioNode)) := by
  let inv : FastSlotIndex g := ⟨.inverse, by change True; trivial⟩
  have hinv : (fastPoleRatio g (fastExtension D)).inverseSlot = fastSlotEquiv g inv := by
    rfl
  have hslot :
      ((fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot)).1 =
        FastSlot.inverse := by
    rw [hinv, Equiv.symm_apply_apply]
  have hrow :
      (smallBasePres g (fastChartData A) ν hν).exponent
        (fastPoleRatio g (fastExtension D)).inverseSlot = F.coefficient g.ratioNode := by
    change smallSlotExponent g ν
      (((fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot)).1) = _
    rw [hslot]
    simp [smallSlotExponent, fastSlotExponent]
  have hfactor :
      (smallBasePres g (fastChartData A) ν hν).factor
        (fastPoleRatio g (fastExtension D)).inverseSlot (complexOrdinaryPart x) =
          Complex.exp (-(fastExtension D).background (complexOrdinaryPart x) g.ratioNode) := by
    change smallSlotFactor g (fastChartData A) ν
      (((fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot)).1)
      (complexOrdinaryPart x) = _
    rw [hslot]
    simp [smallSlotFactor, fastSlotFactor]
  change flagShiftFrom (fastExtension D) 0
      ((smallBasePres g (fastChartData A) ν hν).exponent
        ((fastPoleRatio g (fastExtension D)).inverseSlot)) x *
      (smallBasePres g (fastChartData A) ν hν).factor
        (fastPoleRatio g (fastExtension D)).inverseSlot (complexOrdinaryPart x) = _
  rw [hrow, hfactor]
  simp only [flagShiftFrom, Nat.zero_le, ↓reduceIte]
  rw [show -(∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales (fastExtension D) x l +
      (fastExtension D).background (complexOrdinaryPart x) g.ratioNode) =
        (-(∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales (fastExtension D) x l)) +
          (-(fastExtension D).background (complexOrdinaryPart x) g.ratioNode) by ring,
    ← Complex.exp_add]

set_option maxHeartbeats 1000000

/-- Along small balls around a test input the inverse argument changes by a small multiple of its own size.
Source: `08-mixed.tex:1144–1183`. -/
theorem smallInverseArgument_relative_motion {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G) (ν : ℝ)
    (hν : 0 ≤ ν) :
    ∃ C₀ κ₃ c₃ : ℝ, 1 ≤ C₀ ∧ 0 ≤ κ₃ ∧ 0 ≤ c₃ ∧
      ∀ (j : ℕ) (W s ε : ℝ), j ≤ g.retirementNode.val → 1 ≤ W → 0 ≤ s → 0 < ε → ε ≤ 1 →
      ∀ x₀ x : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius →
        (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
        (∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x₀ l).re| ≤ s) →
        ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) →
        ‖(smallBasePres g (fastChartData A) ν hν).argument
            (fastPoleRatio g (fastExtension D)).inverseSlot x -
          (smallBasePres g (fastChartData A) ν hν).argument
            (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ ≤
          ε * κ₃ * Real.exp (c₃ * s) *
            ‖(smallBasePres g (fastChartData A) ν hν).argument
              (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ := by
  choose Ls hLs using fun l : Fin m => fastBackground_lipschitz (A := A) (g := g) κ l
  let L : ℝ := ∑ l, Ls l
  have hLsnonneg : ∀ l : Fin m, 0 ≤ Ls l := fun l => (hLs l).1
  have hLnonneg : 0 ≤ L := by
    dsimp [L]
    exact Finset.sum_nonneg fun l _ => hLsnonneg l
  have hL : ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
      ∀ l : Fin m, ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ‖(fastExtension D).background w l - (fastExtension D).background w' l‖ ≤
          L * ‖w - w'‖ := by
    intro w hw l w' hw'
    have hsingle : Ls l ≤ ∑ q, Ls q :=
      Finset.single_le_sum (f := Ls) (fun q _ => hLsnonneg q) (Finset.mem_univ l)
    calc
      ‖(fastExtension D).background w l - (fastExtension D).background w' l‖ ≤
          Ls l * ‖w - w'‖ := (hLs l).2 w hw w' hw'
      _ ≤ L * ‖w - w'‖ := by
        dsimp [L]
        exact mul_le_mul_of_nonneg_right hsingle (norm_nonneg _)
  let rowNorm : ℝ := ∑ l, |F.coefficient g.ratioNode l|
  let R : ℝ := 1 + rowNorm
  let Sc : ℝ := ∑ i, ∑ l, |F.coefficient i l|
  let T : ℝ := 4 * (1 + Sc)
  let C₀ : ℝ := 1 + 2 / κ.radius + (L + 1) * R * T
  have hrowNorm : 0 ≤ rowNorm := by positivity
  have hR : 1 ≤ R := by dsimp [R]; nlinarith [hrowNorm]
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hSc : 0 ≤ Sc := by positivity
  have hT : 1 ≤ T := by dsimp [T]; nlinarith [hSc]
  have hLplus : 0 ≤ L + 1 := by linarith [hLnonneg]
  have hRnonneg : 0 ≤ R := by linarith [hR]
  have hTnonneg : 0 ≤ T := by linarith [hT]
  have hprod : 0 ≤ (L + 1) * R * T :=
    mul_nonneg (mul_nonneg hLplus hRnonneg) hTnonneg
  have hinvnonneg : 0 ≤ 2 / κ.radius := div_nonneg (by norm_num) κ.radius_pos.le
  have hC₀ : 1 ≤ C₀ := by dsimp [C₀]; nlinarith [hprod, hinvnonneg]
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le (by norm_num) hC₀
  have hC₀rad : 2 / κ.radius ≤ C₀ := by
    dsimp [C₀]
    calc
      2 / κ.radius ≤ 1 + 2 / κ.radius := by linarith
      _ ≤ 1 + 2 / κ.radius + (L + 1) * R * T := le_add_of_nonneg_right hprod
  have hC₀big : (L + 1) * R * T ≤ C₀ := by
    dsimp [C₀]
    have hradnonneg : 0 ≤ 1 + 2 / κ.radius := by linarith [hinvnonneg]
    calc
      (L + 1) * R * T ≤ (1 + 2 / κ.radius) + (L + 1) * R * T :=
        le_add_of_nonneg_left hradnonneg
      _ = 1 + 2 / κ.radius + (L + 1) * R * T := by ring
  have hfactorC₀ : (L + 1) * R ≤ C₀ := by
    have hnonneg : 0 ≤ (L + 1) * R := mul_nonneg hLplus hRnonneg
    have hmul := mul_le_mul_of_nonneg_left hT hnonneg
    exact le_trans (by simpa only [mul_one] using hmul) hC₀big
  have hCLR : L * R ≤ C₀ := by
    have hLR : L * R ≤ (L + 1) * R :=
      mul_le_mul_of_nonneg_right (by linarith [hLnonneg]) hRnonneg
    exact le_trans hLR hfactorC₀
  have hC₀T : T ≤ C₀ := by
    have hfac : 1 ≤ (L + 1) * R := by
      calc
        1 = 1 * 1 := by ring
        _ ≤ (L + 1) * R := mul_le_mul (by linarith [hLnonneg]) hR (by norm_num) hLplus
    have hmul := mul_le_mul_of_nonneg_right hfac hTnonneg
    exact le_trans (by simpa only [one_mul] using hmul) hC₀big
  refine ⟨C₀, 2, 0, hC₀, by norm_num, by norm_num, ?_⟩
  intro j W s ε hj hW hs hε hεle x₀ x hx₀ hxscales hxreal hclose
  let den : ℝ := (C₀ * W) ^ (m + 1)
  have hbase : 1 ≤ C₀ * W := by nlinarith [hC₀, hW]
  have hdenC₀ : C₀ ≤ den := by
    dsimp [den]
    rw [pow_succ]
    have hp : 1 ≤ (C₀ * W) ^ m := one_le_pow₀ hbase
    nlinarith [hp, hbase]
  have hdenpos : 0 < den := by
    dsimp [den]
    exact pow_pos (lt_of_lt_of_le (by norm_num) hbase) _
  have hrad : ε / den ≤ ε / C₀ :=
    div_le_div_of_nonneg_left hε.le hC₀pos hdenC₀
  have hdistx : ‖x - x₀‖ < ε / C₀ := lt_of_lt_of_le hclose hrad
  have hordnorm :
      ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro q
    simpa [complexOrdinaryPart] using
      (norm_le_pi_norm (x - x₀) (Fin.castAdd k q))
  have hordsmall : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ < ε / C₀ :=
    lt_of_le_of_lt hordnorm hdistx
  have hInvC₀ : 1 / C₀ ≤ κ.radius / 2 := by
    have h₁ : 1 / C₀ ≤ 1 / (2 / κ.radius) :=
      one_div_le_one_div_of_le (div_pos (by norm_num) κ.radius_pos) hC₀rad
    have h₂ : 1 / (2 / κ.radius) = κ.radius / 2 := by
      field_simp [ne_of_gt κ.radius_pos]
    rw [h₂] at h₁
    exact h₁
  have hεC₀ : ε / C₀ ≤ κ.radius / 2 := by
    exact (div_le_div_of_nonneg_right hεle hC₀pos.le).trans hInvC₀
  have hx₀ball : complexOrdinaryPart x₀ ∈
      Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) := by
    exact Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith [κ.radius_pos]) hx₀)
  have hx₀center : dist (fun i => (b i : ℂ)) (complexOrdinaryPart x₀) < κ.radius := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hx₀
  have hwdist : dist (complexOrdinaryPart x₀) (complexOrdinaryPart x) < ε / C₀ := by
    rw [dist_comm, dist_eq_norm]
    exact hordsmall
  have hxball : complexOrdinaryPart x ∈
      Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) := by
    apply Metric.mem_closedBall.mpr
    rw [dist_comm]
    have hballStrict : dist (fun i => (b i : ℂ)) (complexOrdinaryPart x) <
        2 * κ.radius := by
      calc
        dist (fun i => (b i : ℂ)) (complexOrdinaryPart x) ≤
            dist (fun i => (b i : ℂ)) (complexOrdinaryPart x₀) +
              dist (complexOrdinaryPart x₀) (complexOrdinaryPart x) := dist_triangle _ _ _
        _ < κ.radius + ε / C₀ := add_lt_add hx₀center hwdist
        _ < 2 * κ.radius := by nlinarith [hεC₀, κ.radius_pos]
    exact hballStrict.le
  let E := fastExtension D
  let w₀ := complexOrdinaryPart x₀
  let w := complexOrdinaryPart x
  let δ : ℝ := (L + 1) * ‖x - x₀‖
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδle : δ ≤ (L + 1) * (ε / den) := by
    dsimp [δ]
    exact mul_le_mul_of_nonneg_left (le_of_lt hclose) (by linarith)
  have hbaseT : T * W ≤ C₀ * W := mul_le_mul_of_nonneg_right hC₀T (by linarith [hW])
  have hpowT : (T * W) ^ m ≤ (C₀ * W) ^ m := by gcongr
  have hfactorW : (L + 1) * R ≤ C₀ * W := by
    have hC₀W : C₀ ≤ C₀ * W := by
      calc
        C₀ = C₀ * 1 := by ring
        _ ≤ C₀ * W := mul_le_mul_of_nonneg_left hW hC₀pos.le
    exact le_trans hfactorC₀ hC₀W
  have hdenBudget : (L + 1) * R * (T * W) ^ m ≤ den := by
    dsimp [den]
    rw [pow_succ]
    calc
      (L + 1) * R * (T * W) ^ m ≤ (C₀ * W) * (T * W) ^ m := by gcongr
      _ ≤ (C₀ * W) * (C₀ * W) ^ m := by gcongr
      _ = (C₀ * W) ^ m * (C₀ * W) := by ring
  have hfrac : ((L + 1) * (T * W) ^ m) / den ≤ 1 / R := by
    rw [div_le_div_iff₀ hdenpos hRpos]
    simpa [mul_assoc, mul_left_comm, mul_comm] using hdenBudget
  have hscaleBudget : δ * (T * W) ^ m ≤ ε / R := by
    calc
      δ * (T * W) ^ m ≤ ((L + 1) * (ε / den)) * (T * W) ^ m := by gcongr
      _ = ε * (((L + 1) * (T * W) ^ m) / den) := by ring
      _ ≤ ε * (1 / R) := mul_le_mul_of_nonneg_left hfrac hε.le
      _ = ε / R := by ring
  have hsmall : δ * (T * W) ^ m ≤ 1 := by
    calc
      δ * (T * W) ^ m ≤ ε / R := hscaleBudget
      _ ≤ 1 := (div_le_one₀ hRpos).2 (by linarith [hεle, hR])
  have hZ : ∀ l : Fin m, g.retirementNode ≤ l →
      ‖flagScaleVector F (E.background w₀) (complexFreePart x₀) l‖ ≤ W := by
    intro l hl
    have hjl : j ≤ l.val := by
      have hretl : g.retirementNode.val ≤ l.val := Fin.le_def.mp hl
      omega
    simpa [flagScales, E, w₀] using hxscales l hjl
  have hB : ∀ l : Fin m, ‖E.background w l - E.background w₀ l‖ ≤ δ := by
    intro l
    have hLip := hL w hxball l w₀ hx₀ball
    calc
      ‖E.background w l - E.background w₀ l‖ ≤ L * ‖w - w₀‖ := hLip
      _ ≤ L * ‖x - x₀‖ := mul_le_mul_of_nonneg_left hordnorm hLnonneg
      _ ≤ δ := by
        dsimp [δ]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (x - x₀))
  have hX : ∀ t : Fin k, g.retirementNode ≤ F.freeNode t →
      ‖complexFreePart x t - complexFreePart x₀ t‖ ≤ δ := by
    intro t _
    have hcoord : ‖complexFreePart x t - complexFreePart x₀ t‖ ≤ ‖x - x₀‖ := by
      simpa [complexFreePart] using
        (norm_le_pi_norm (x - x₀) (Fin.natAdd n t))
    calc
      ‖complexFreePart x t - complexFreePart x₀ t‖ ≤ ‖x - x₀‖ := hcoord
      _ ≤ δ := by
        dsimp [δ]
        have hcoeff : 1 ≤ L + 1 := by linarith [hLnonneg]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hcoeff (norm_nonneg (x - x₀))
  have hpert := flagScaleVector_perturb F g.retirementNode hW hδ hZ hB hX
    (by simpa [T, Sc] using hsmall)
  have hscale : ∀ l : Fin m, g.retirementNode ≤ l →
      ‖flagScales E x l - flagScales E x₀ l‖ ≤ ε / R := by
    intro l hl
    have := hpert l hl
    simpa [flagScales, E, w, w₀, T] using le_trans this hscaleBudget
  let H : ComplexSpace (n + k) → ℂ := fun y =>
    ∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales E y l +
      E.background (complexOrdinaryPart y) g.ratioNode
  have hHdiff : H x - H x₀ =
      (∑ l, (F.coefficient g.ratioNode l : ℂ) *
        (flagScales E x l - flagScales E x₀ l)) +
        (E.background w g.ratioNode - E.background w₀ g.ratioNode) := by
    dsimp [H]
    have hsplit :
        (∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales E x l) +
          E.background (complexOrdinaryPart x) g.ratioNode -
            ((∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales E x₀ l) +
              E.background (complexOrdinaryPart x₀) g.ratioNode) =
          ((∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales E x l) -
            (∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales E x₀ l)) +
              (E.background (complexOrdinaryPart x) g.ratioNode -
                E.background (complexOrdinaryPart x₀) g.ratioNode) := by abel
    rw [hsplit, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hrow :
      ‖∑ l, (F.coefficient g.ratioNode l : ℂ) *
          (flagScales E x l - flagScales E x₀ l)‖ ≤ rowNorm * (ε / R) := by
    calc
      ‖∑ l, (F.coefficient g.ratioNode l : ℂ) *
          (flagScales E x l - flagScales E x₀ l)‖ ≤
          ∑ l, ‖(F.coefficient g.ratioNode l : ℂ) *
            (flagScales E x l - flagScales E x₀ l)‖ := norm_sum_le _ _
      _ ≤ ∑ l, |F.coefficient g.ratioNode l| * (ε / R) := by
        apply Finset.sum_le_sum
        intro l _
        by_cases hl : g.retirementNode ≤ l
        · have hsl := hscale l hl
          calc
            ‖(F.coefficient g.ratioNode l : ℂ) *
                (flagScales E x l - flagScales E x₀ l)‖ =
                |F.coefficient g.ratioNode l| *
                  ‖flagScales E x l - flagScales E x₀ l‖ := by
                    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ |F.coefficient g.ratioNode l| * (ε / R) :=
                mul_le_mul_of_nonneg_left hsl (abs_nonneg _)
        · have hlt : l < g.retirementNode := Fin.lt_def.mpr (lt_of_not_ge hl)
          have hzero := g.retirement_before l hlt
          simp [hzero]
      _ = rowNorm * (ε / R) := by
        dsimp [rowNorm]
        rw [← Finset.sum_mul]
  have hbg : ‖E.background w g.ratioNode - E.background w₀ g.ratioNode‖ ≤ ε / R := by
    have hLip := hL w hxball g.ratioNode w₀ hx₀ball
    have hLR : L / C₀ ≤ 1 / R := by
      rw [div_le_div_iff₀ hC₀pos hRpos]
      simpa only [one_mul] using hCLR
    calc
      ‖E.background w g.ratioNode - E.background w₀ g.ratioNode‖ ≤
          L * ‖w - w₀‖ := hLip
      _ ≤ L * (ε / C₀) := mul_le_mul_of_nonneg_left (le_of_lt hordsmall) hLnonneg
      _ = ε * (L / C₀) := by ring
      _ ≤ ε * (1 / R) := mul_le_mul_of_nonneg_left hLR hε.le
      _ = ε / R := by ring
  have hH : ‖H x - H x₀‖ ≤ ε := by
    rw [hHdiff]
    calc
      ‖(∑ l, (F.coefficient g.ratioNode l : ℂ) *
          (flagScales E x l - flagScales E x₀ l)) +
          (E.background w g.ratioNode - E.background w₀ g.ratioNode)‖ ≤
          ‖∑ l, (F.coefficient g.ratioNode l : ℂ) *
            (flagScales E x l - flagScales E x₀ l)‖ +
              ‖E.background w g.ratioNode - E.background w₀ g.ratioNode‖ := norm_add_le _ _
      _ ≤ rowNorm * (ε / R) + ε / R := add_le_add hrow hbg
      _ = ε := by
        dsimp [R]
        field_simp [ne_of_gt hRpos]
        ring
  have hargx : (smallBasePres g (fastChartData A) ν hν).argument
      (fastPoleRatio g (fastExtension D)).inverseSlot x = Complex.exp (-H x) := by
    simpa [H, E, w] using smallInverseArgument_exp g ν hν x
  have harg₀ : (smallBasePres g (fastChartData A) ν hν).argument
      (fastPoleRatio g (fastExtension D)).inverseSlot x₀ = Complex.exp (-H x₀) := by
    simpa [H, E, w₀] using smallInverseArgument_exp g ν hν x₀
  have hdelta : ‖-(H x - H x₀)‖ ≤ 1 := by
    rw [norm_neg]
    exact hH.trans hεle
  have hExp := Complex.norm_exp_sub_one_le hdelta
  calc
    ‖(smallBasePres g (fastChartData A) ν hν).argument
          (fastPoleRatio g (fastExtension D)).inverseSlot x -
        (smallBasePres g (fastChartData A) ν hν).argument
          (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ =
      ‖Complex.exp (-H x) - Complex.exp (-H x₀)‖ := by rw [hargx, harg₀]
    _ = ‖Complex.exp (-H x₀)‖ * ‖Complex.exp (-(H x - H x₀)) - 1‖ := by
      have heq : Complex.exp (-H x) - Complex.exp (-H x₀) =
          Complex.exp (-H x₀) * (Complex.exp (-(H x - H x₀)) - 1) := by
        have hsum : -H x = -H x₀ + (-(H x - H x₀)) := by ring
        rw [hsum, Complex.exp_add]
        ring
      rw [heq, norm_mul]
    _ = ‖(smallBasePres g (fastChartData A) ν hν).argument
          (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ *
        ‖Complex.exp (-(H x - H x₀)) - 1‖ := by rw [← harg₀]
    _ ≤ ‖(smallBasePres g (fastChartData A) ν hν).argument
          (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ * (2 * ε) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hdelta' : ‖-(H x - H x₀)‖ ≤ ε := by simpa only [norm_neg] using hH
        exact hExp.trans (mul_le_mul_of_nonneg_left hdelta' (by norm_num))
    _ = ε * 2 * Real.exp (0 * s) *
        ‖(smallBasePres g (fastChartData A) ν hν).argument
          (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ := by
        rw [zero_mul, Real.exp_zero]
        ring


set_option maxHeartbeats 1000000 in
/-- A truncation `∑_{q ≤ J} a_q h^q` of one damping series stays within the geometric majorant whenever
`J ‖h‖` is at most the fixed cutoff, with no sector condition on `h`. The coefficients are Cauchy bounds on the
mass disks, and the resulting polynomial growth is absorbed by the geometric mass fibers.
Source: `08-mixed.tex:737–768,1166–1183`. -/
private theorem smallFullPolynomial_norm_le {G : MixedTreeCoefficients S} (I : MixedSmallInputs G)
    (ν : ℝ) (hν : 0 ≤ ν) (l : ℕ) (y : ℂ × MixedCoefficientPoint S)
    (hy : y ∈ mixedSmallDampingRoom G (64 * mixedContourBase (mixedRoomData S)))
    (h : ℂ) (J : ℕ)
    (hJ : (J : ℝ) * ‖h‖ ≤ geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio) :
    ‖mixedSmallFullPolynomial S ν l J (h, y)‖ ≤
      geometricGevreyBound
        (mixedSmallGevreyData G (64 * mixedContourBase (mixedRoomData S)) I.disks I.actual ν) := by
  classical
  let lam : ℝ := 64 * mixedContourBase (mixedRoomData S)
  let D := mixedSmallGevreyData G lam I.disks I.actual ν
  let f : MixedSmallActualIndex S → ℂ → ℂ := fun i z => mixedSmallActualTerm S ν l i (z, y)
  let Tcalc : NormalizedTaylorCalculus := normalizedTaylorCalculus
  have hpoly : mixedSmallFullPolynomial S ν l J (h, y) =
      ∑ q ∈ Finset.range (J + 1), (∑' i, gevreyTaylorCoefficient (f i) q) * h ^ q := by
    unfold mixedSmallFullPolynomial
    refine Finset.sum_congr rfl ?_
    intro q _
    have hcoeff := I.actual.coefficient_eq ν hν l q y hy
    have hsum : mixedSmallActualCoefficient S ν l q y =
        ∑' i, gevreyTaylorCoefficient (f i) q := by
      simp [mixedSmallActualCoefficient, gevreyTaylorCoefficient, f]
    rw [← hcoeff, hsum]
  have hcoeffSum : ∀ q, Summable fun i => gevreyTaylorCoefficient (f i) q := by
    intro q
    simpa [f, gevreyTaylorCoefficient] using I.actual.coefficient_summable ν hν l q y hy
  have htermSum : ∀ q, Summable fun i => gevreyTaylorCoefficient (f i) q * h ^ q :=
    fun q => (hcoeffSum q).mul_right (h ^ q)
  have hinter : ∑' i, gevreyTaylorPolynomial (f i) J h =
      ∑ q ∈ Finset.range (J + 1), (∑' i, gevreyTaylorCoefficient (f i) q) * h ^ q := by
    have hswap := Summable.tsum_finsetSum (s := Finset.range (J + 1))
      (f := fun q i => gevreyTaylorCoefficient (f i) q * h ^ q) (fun q _ => htermSum q)
    simp only [gevreyTaylorPolynomial]
    rw [hswap]
    refine Finset.sum_congr rfl ?_
    intro q _
    rw [tsum_mul_right]
  rw [hpoly, ← hinter]
  have hp := geometricGevrey_parameter_facts D
  have hmaj : 0 ≤ ∑' i, D.majorant i := tsum_nonneg D.nonnegative
  by_cases hh : h = 0
  · subst h
    have hpoint : ∀ i, ‖gevreyTaylorPolynomial (f i) J 0‖ ≤ D.majorant i := by
      intro i
      let R : ℝ := D.radius / (1 + (D.mass i : ℝ))
      have hR : 0 < R := div_pos D.radius_positive (by positivity)
      have hcauchy := Tcalc.coefficient (f i) R (D.majorant i) hR (D.nonnegative i)
        (I.actual.term_disk ν hν l i y hy).1 (I.actual.term_disk ν hν l i y hy).2
      have hpol := Tcalc.polynomial (f i) R (D.majorant i) hR (D.nonnegative i) hcauchy J 0
      simpa using hpol
    have hnormSum : Summable fun i => ‖gevreyTaylorPolynomial (f i) J 0‖ :=
      D.summable.of_nonneg_of_le (fun i => norm_nonneg _) hpoint
    calc
      ‖∑' i, gevreyTaylorPolynomial (f i) J 0‖ ≤ ∑' i, ‖gevreyTaylorPolynomial (f i) J 0‖ :=
        norm_tsum_le_tsum_norm hnormSum
      _ ≤ ∑' i, D.majorant i := hnormSum.tsum_le_tsum hpoint D.summable
      _ ≤ geometricGevreyBound D := by
        have hcover := hp.bound_covers
        have hhigh : 0 ≤ 2 * D.fiberConstant * Real.exp ((-Real.log D.ratio) / 8) /
            (1 - Real.sqrt D.ratio) := hp.high_nonnegative
        linarith
  · have ht : 0 < ‖h‖ := by
      have := norm_nonneg h
      exact lt_of_le_of_ne this (by
        intro hz
        exact hh (norm_eq_zero.mp hz.symm))
    let t : ℝ := ‖h‖
    have ht' : 0 < t := ht
    let gM : ℕ → ℝ := fun M => 1 + (1 + (1 + (M : ℝ)) * t / D.radius) ^ J
    have hg0 : ∀ M, 0 ≤ gM M := by
      intro M
      have hbase : 0 ≤ 1 + (1 + (M : ℝ)) * t / D.radius := by
        exact add_nonneg zero_le_one
          (div_nonneg (mul_nonneg (by positivity) ht'.le) D.radius_positive.le)
      dsimp [gM]
      exact add_nonneg zero_le_one (pow_nonneg hbase J)
    have hsqrt_pos : 0 < Real.sqrt D.ratio := Real.sqrt_pos.mpr D.ratio_positive
    have hsqrt_lt : Real.sqrt D.ratio < 1 := by
      calc
        Real.sqrt D.ratio < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (le_of_lt D.ratio_positive) D.ratio_small
        _ = 1 := Real.sqrt_one
    let Kgrow : ℝ := 2 * Real.exp ((-Real.log D.ratio) / 8)
    have hgrow : ∀ M, D.ratio ^ M * gM M ≤ Kgrow * (Real.sqrt D.ratio) ^ M := by
      intro M
      have hJt : (J : ℝ) * t ≤ geometricGevreyCutoff D.radius D.ratio := by
        have hrad : D.radius = mixedSmallRatioRadius S := rfl
        have hrat : D.ratio = G.ratio := rfl
        rw [show t = ‖h‖ from rfl, hrad, hrat]
        exact hJ
      have h := gevrey_high_mass_growth D.radius D.ratio D.radius_positive D.ratio_positive
        D.ratio_small M t ht' J hJt
      simpa [gM, Kgrow, t] using h
    have hgeomSum : Summable fun M : ℕ => (Real.sqrt D.ratio) ^ M :=
      summable_geometric_of_lt_one hsqrt_pos.le hsqrt_lt
    have hcompare : Summable fun M : ℕ => Kgrow * (Real.sqrt D.ratio) ^ M :=
      hgeomSum.mul_left Kgrow
    have hscalar : Summable fun M : ℕ => D.ratio ^ M * gM M :=
      hcompare.of_nonneg_of_le
        (fun M => mul_nonneg (pow_nonneg D.ratio_positive.le _) (hg0 M)) hgrow
    have hweighted := (geometricMassCalculus (I := MixedSmallActualIndex S)).weighted_sum D.mass
      D.majorant D.ratio D.fiberConstant D.nonnegative D.summable D.ratio_positive D.ratio_small
      D.fiberConstant_positive.le D.geometric gM hg0 hscalar
    let u : MixedSmallActualIndex S → ℝ := fun i => D.majorant i * gM (D.mass i)
    have hpoint : ∀ i, ‖gevreyTaylorPolynomial (f i) J h‖ ≤ u i := by
      intro i
      let R : ℝ := D.radius / (1 + (D.mass i : ℝ))
      have hR : 0 < R := div_pos D.radius_positive (by positivity)
      have hcauchy := Tcalc.coefficient (f i) R (D.majorant i) hR (D.nonnegative i)
        (I.actual.term_disk ν hν l i y hy).1 (I.actual.term_disk ν hν l i y hy).2
      have hpol := Tcalc.polynomial (f i) R (D.majorant i) hR (D.nonnegative i) hcauchy J h
      have hRform : 1 + ‖h‖ / R = 1 + (1 + (D.mass i : ℝ)) * t / D.radius := by
        dsimp [R, t]
        field_simp
      have hpow : (1 + ‖h‖ / R) ^ J ≤ gM (D.mass i) := by
        rw [hRform]
        dsimp [gM]
        exact le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1)
      calc
        ‖gevreyTaylorPolynomial (f i) J h‖ ≤ D.majorant i * (1 + ‖h‖ / R) ^ J := hpol
        _ ≤ D.majorant i * gM (D.mass i) :=
          mul_le_mul_of_nonneg_left hpow (D.nonnegative i)
        _ = u i := rfl
    have hu : Summable u := hweighted.1
    have hnormSum : Summable fun i => ‖gevreyTaylorPolynomial (f i) J h‖ :=
      hu.of_nonneg_of_le (fun i => norm_nonneg _) hpoint
    have htsum_u : ∑' i, u i ≤ D.fiberConstant * ∑' M : ℕ, D.ratio ^ M * gM M := hweighted.2
    have htail : ∑' M : ℕ, D.ratio ^ M * gM M ≤ Kgrow * ∑' M : ℕ, (Real.sqrt D.ratio) ^ M := by
      calc
        ∑' M, D.ratio ^ M * gM M ≤ ∑' M, Kgrow * (Real.sqrt D.ratio) ^ M :=
          hscalar.tsum_le_tsum hgrow hcompare
        _ = Kgrow * ∑' M, (Real.sqrt D.ratio) ^ M := by rw [tsum_mul_left]
    have hgeo : ∑' M : ℕ, (Real.sqrt D.ratio) ^ M = (1 - Real.sqrt D.ratio)⁻¹ :=
      tsum_geometric_of_lt_one hsqrt_pos.le hsqrt_lt
    have hhigh : D.fiberConstant * ∑' M, D.ratio ^ M * gM M ≤
        2 * D.fiberConstant * Real.exp ((-Real.log D.ratio) / 8) /
          (1 - Real.sqrt D.ratio) := by
      calc
        D.fiberConstant * ∑' M, D.ratio ^ M * gM M ≤
            D.fiberConstant * (Kgrow * ∑' M, (Real.sqrt D.ratio) ^ M) :=
          mul_le_mul_of_nonneg_left htail D.fiberConstant_positive.le
        _ = D.fiberConstant * Kgrow * (1 - Real.sqrt D.ratio)⁻¹ := by
          rw [hgeo]
          ring
        _ = 2 * D.fiberConstant * Real.exp ((-Real.log D.ratio) / 8) /
            (1 - Real.sqrt D.ratio) := by
          dsimp [Kgrow]
          rw [inv_eq_one_div]
          ring
    calc
      ‖∑' i, gevreyTaylorPolynomial (f i) J h‖ ≤ ∑' i, ‖gevreyTaylorPolynomial (f i) J h‖ :=
        norm_tsum_le_tsum_norm hnormSum
      _ ≤ ∑' i, u i := hnormSum.tsum_le_tsum hpoint hu
      _ ≤ D.fiberConstant * ∑' M, D.ratio ^ M * gM M := htsum_u
      _ ≤ 2 * D.fiberConstant * Real.exp ((-Real.log D.ratio) / 8) /
          (1 - Real.sqrt D.ratio) := hhigh
      _ ≤ geometricGevreyBound D := by
        have hcover := hp.bound_covers
        linarith [hmaj]

/-- On the doubled chart ball the ratio unit is at least the real leading ratio times `exp(-3B)`.
Source: `08-mixed.tex:120–126,1166–1183`. -/
private theorem smallPrefix_unit_floor {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) (w : ComplexSpace n)
    (hw : w ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius)) :
    g.leadingCoeff 0 / g.leadingCoeff 1 * Real.exp (-3 * κ.backgroundBound) ≤
      ‖g.ratioUnit (fastExtension D) w‖ := by
  have h0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have h1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hB0 := κ.ball_background w hw (g.leadingNode 0)
  have hB1 := κ.ball_background w hw (g.leadingNode 1)
  have hBk := κ.ball_background w hw g.ratioNode
  have hreal : -3 * κ.backgroundBound ≤
      ((fastExtension D).background w (g.leadingNode 0) -
        (fastExtension D).background w (g.leadingNode 1) -
        (fastExtension D).background w g.ratioNode).re := by
    have h0' := (Complex.abs_re_le_norm _).trans hB0
    have h1' := (Complex.abs_re_le_norm _).trans hB1
    have hk' := (Complex.abs_re_le_norm _).trans hBk
    have h0lo : -κ.backgroundBound ≤ ((fastExtension D).background w (g.leadingNode 0)).re :=
      (abs_le.mp h0').1
    have h1hi : ((fastExtension D).background w (g.leadingNode 1)).re ≤ κ.backgroundBound :=
      (abs_le.mp h1').2
    have hkhi : ((fastExtension D).background w g.ratioNode).re ≤ κ.backgroundBound :=
      (abs_le.mp hk').2
    simp only [Complex.sub_re]
    linarith [h0lo, h1hi, hkhi]
  dsimp [MixedUnbalancedGeometry.ratioUnit, otherMixedClock]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos h0 h1), Complex.norm_exp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hreal)
    (div_nonneg h0.le h1.le)

/-- Twice the slot polydisc keeps both clock corrections within `1/4`.
Source: `08-mixed.tex:105–111,1166–1183`. -/
private theorem smallPrefix_theta_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (hz : ∀ t, ‖z t‖ ≤ 2 * κ.slot) (c : Fin 2) :
    ‖smallTheta g c z‖ ≤ 1 / 4 := by
  classical
  have hslotSum : κ.slot *
      (∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) ≤ 1 / 8 := by
    have hnn : 0 ≤ ∑ s : FastSlotIndex g,
        (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
    have := κ.slot_small
    nlinarith [κ.slot_pos, hnn]
  have hsum : (∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖) ≤
      ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) := by
    refine Finset.sum_le_sum fun s _ => ?_
    rcases (show c.val = 0 ∨ c.val = 1 by omega) with hc | hc
    · have hc0 : c = 0 := Fin.ext hc
      subst hc0
      exact le_add_of_nonneg_right (norm_nonneg _)
    · have hc1 : c = 1 := Fin.ext hc
      subst hc1
      exact le_add_of_nonneg_left (norm_nonneg _)
  calc
    ‖smallTheta g c z‖ = ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖ := by
      simp [smallTheta]
    _ ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t‖ := norm_sum_le _ _
    _ ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ * (2 * κ.slot) := by
      refine Finset.sum_le_sum fun t _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hz t) (norm_nonneg _)
    _ = (∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) * (2 * κ.slot) := by
      rw [Finset.sum_mul]
    _ = (∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖) * (2 * κ.slot) := by
      rw [(fastSlotEquiv g).symm.sum_comp (fun s : FastSlotIndex g => ‖fastThetaCoeff g c s.1‖)]
    _ ≤ (∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) *
        (2 * κ.slot) := by
      exact mul_le_mul_of_nonneg_right hsum (mul_nonneg (by norm_num) κ.slot_pos.le)
    _ ≤ 1 / 4 := by nlinarith [hslotSum, κ.slot_pos]

/-- The presentation coefficient room sits inside the damping coefficient room.
Source: `08-mixed.tex:306–325,737–753`. -/
private theorem smallPrefix_coeff128_sub_64 (G : MixedTreeCoefficients S)
    {pt : MixedCoefficientPoint S} (hpt : pt ∈ smallCoefficientRoom G) :
    pt ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) := by
  let β := mixedContourBase (mixedRoomData S)
  have hβ : 0 < β := lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
  simp only [smallCoefficientRoom, mixedSmallCoefficientRoom, mixedCoefficientBox,
    Set.mem_setOf_eq] at hpt ⊢
  rcases hpt with ⟨ha, hb, hi, hp⟩
  have hdiv : ∀ c : ℝ, 0 < c → c / (128 * β) < c / (64 * β) := by
    intro c hc
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hβ, hc]
  have ha' : ‖pt.1‖ < 2 * G.amplitude / (64 * β) :=
    lt_trans ha (hdiv _ (mul_pos (by norm_num) G.amplitude_positive))
  have hb' : ‖pt.2.1‖ < 2 * G.amplitude / (64 * β) :=
    lt_trans hb (hdiv _ (mul_pos (by norm_num) G.amplitude_positive))
  have hi' : ‖pt.2.2.1 - (S.stateCenter : ℂ)‖ < 2 * G.inputRadius / (64 * β) :=
    lt_trans hi (hdiv _ (mul_pos (by norm_num) G.input_positive))
  have hp' : ‖pt.2.2.2 - complexify S.parameterCenter‖ < 2 * G.parameterRadius / (64 * β) :=
    lt_trans hp (hdiv _ (mul_pos (by norm_num) G.parameter_positive))
  exact ⟨ha', hb', hi', hp'⟩

/-- With corrections at most `1/4`, the inverse ratio is at most `5/3` times the inverse slot over the unit.
Source: `08-mixed.tex:120–126,755–768`. -/
private theorem smallPrefix_inverseRatio_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w : ComplexSpace n)
    (hz : ∀ t, ‖z t‖ ≤ 2 * κ.slot) :
    ‖smallInverseRatio g (fastExtension D) (z, w)‖ ≤
      ‖z (fastPoleRatio g (fastExtension D)).inverseSlot‖ * (5 / 3) /
        ‖g.ratioUnit (fastExtension D) w‖ := by
  have hθ0 := smallPrefix_theta_le g κ z hz 0
  have hθ1 := smallPrefix_theta_le g κ z hz 1
  have hnumEq : (∑ t, (fastPoleRatio g (fastExtension D)).numerator t w * z t) =
      smallTheta g 0 z := by simp [fastPoleRatio, smallTheta]
  have hdenEq : (∑ t, (fastPoleRatio g (fastExtension D)).denominator t w * z t) =
      smallTheta g 1 z := by simp [fastPoleRatio, smallTheta, otherMixedClock]
  have hlow : (3 / 4 : ℝ) ≤ ‖(1 : ℂ) + smallTheta g 0 z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-smallTheta g 0 z)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    linarith
  have hhigh : ‖(1 : ℂ) + smallTheta g 1 z‖ ≤ 5 / 4 := by
    have h := norm_add_le (1 : ℂ) (smallTheta g 1 z)
    rw [norm_one] at h
    linarith
  have hval : smallInverseRatio g (fastExtension D) (z, w) =
      z (fastPoleRatio g (fastExtension D)).inverseSlot * (1 + smallTheta g 1 z) /
        (g.ratioUnit (fastExtension D) w * (1 + smallTheta g 0 z)) := by
    simp only [smallInverseRatio, hnumEq, hdenEq]
    rw [show (fastPoleRatio g (fastExtension D)).unit =
      g.ratioUnit (fastExtension D) from rfl]
  rw [hval, norm_div, norm_mul, norm_mul]
  have hnumle : ‖z (fastPoleRatio g (fastExtension D)).inverseSlot‖ *
      ‖(1 : ℂ) + smallTheta g 1 z‖ ≤
      ‖z (fastPoleRatio g (fastExtension D)).inverseSlot‖ * (5 / 4) :=
    mul_le_mul_of_nonneg_left hhigh (norm_nonneg _)
  by_cases hzero : ‖g.ratioUnit (fastExtension D) w‖ * ‖(1 : ℂ) + smallTheta g 0 z‖ = 0
  · have hdiv0 : ‖z (fastPoleRatio g (fastExtension D)).inverseSlot‖ *
        ‖(1 : ℂ) + smallTheta g 1 z‖ /
        (‖g.ratioUnit (fastExtension D) w‖ * ‖(1 : ℂ) + smallTheta g 0 z‖) = 0 := by
      rw [hzero, div_zero]
    rw [hdiv0]
    positivity
  · have hdenpos : 0 < ‖g.ratioUnit (fastExtension D) w‖ * ‖(1 : ℂ) + smallTheta g 0 z‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hzero)
    have hdenle : ‖g.ratioUnit (fastExtension D) w‖ * (3 / 4) ≤
        ‖g.ratioUnit (fastExtension D) w‖ * ‖(1 : ℂ) + smallTheta g 0 z‖ :=
      mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
    calc
      ‖z (fastPoleRatio g (fastExtension D)).inverseSlot‖ *
          ‖(1 : ℂ) + smallTheta g 1 z‖ /
          (‖g.ratioUnit (fastExtension D) w‖ * ‖(1 : ℂ) + smallTheta g 0 z‖) ≤
          ‖z (fastPoleRatio g (fastExtension D)).inverseSlot‖ * (5 / 4) /
            (‖g.ratioUnit (fastExtension D) w‖ * ‖(1 : ℂ) + smallTheta g 0 z‖) :=
        div_le_div_of_nonneg_right hnumle hdenpos.le
      _ ≤ ‖z (fastPoleRatio g (fastExtension D)).inverseSlot‖ * (5 / 4) /
            (‖g.ratioUnit (fastExtension D) w‖ * (3 / 4)) := by
        have hunitpos : 0 < ‖g.ratioUnit (fastExtension D) w‖ := by
          apply lt_of_le_of_ne (norm_nonneg _)
          intro hz
          apply hzero
          rw [hz.symm, zero_mul]
        refine div_le_div_of_nonneg_left ?_ (mul_pos hunitpos (by norm_num)) hdenle
        · positivity
      _ = ‖z (fastPoleRatio g (fastExtension D)).inverseSlot‖ * (5 / 3) /
            ‖g.ratioUnit (fastExtension D) w‖ := by
        field_simp

private def smallPrefix_prefBound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) (ν : ℝ) : ℝ :=
  (max 1 (g.leadingCoeff 0 * (5 / 4))) ^
      (mixedSmallClusterBound S ν + mixedSmallInverseShift S ν) *
    (max 1 ((4 / (3 * g.leadingCoeff 1)) * (2 * κ.slot))) ^
      (mixedSmallInverseShift S ν)

private def smallPrefix_baseBound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (ν : ℝ) : ℝ :=
  ‖(S.stateCenter : ℂ)‖ +
      2 * G.inputRadius / (64 * mixedContourBase (mixedRoomData S)) +
    (mixedSmallClusterBound S ν : ℝ) * smallPrefix_prefBound g κ ν *
      geometricGevreyBound
        (mixedSmallGevreyData G (64 * mixedContourBase (mixedRoomData S)) I.disks I.actual ν)

private theorem smallPrefix_pow_le_max (x : ℝ) (n m : ℕ) (hx : 0 ≤ x) (hnm : n ≤ m) :
    x ^ n ≤ (max 1 x) ^ m := by
  by_cases hx1 : x ≤ 1
  · exact (pow_le_one₀ hx hx1).trans (one_le_pow₀ (le_max_left (1 : ℝ) x))
  · have hx1' : 1 < x := lt_of_not_ge hx1
    rw [max_eq_right hx1'.le]
    exact pow_le_pow_right₀ hx1'.le hnm

private theorem smallPrefix_clockPrefactor_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) (ν : ℝ) (l : ℕ)
    (hl : l < mixedSmallClusterBound S ν)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (hz : ∀ t, ‖z t‖ ≤ 2 * κ.slot) :
    ‖smallClockPrefactor g ν l z‖ ≤ smallPrefix_prefBound g κ ν := by
  have hθ0 := smallPrefix_theta_le g κ z hz 0
  have hθ1 := smallPrefix_theta_le g κ z hz 1
  have hA0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hA1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hslot1 : ∀ t, ‖z t‖ ≤ 1 := by
    intro t
    have hs := κ.slot_le
    have ht := hz t
    nlinarith
  have hlow0 : (3 / 4 : ℝ) ≤ ‖(1 : ℂ) + smallTheta g 0 z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-smallTheta g 0 z)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    linarith
  have hlow1 : (3 / 4 : ℝ) ≤ ‖(1 : ℂ) + smallTheta g 1 z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-smallTheta g 1 z)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    linarith
  have hhigh0 : ‖(1 : ℂ) + smallTheta g 0 z‖ ≤ 5 / 4 := by
    have h := norm_add_le (1 : ℂ) (smallTheta g 0 z)
    rw [norm_one] at h
    linarith
  have hexp : l + mixedSmallInverseShift S ν ≤
      mixedSmallClusterBound S ν + mixedSmallInverseShift S ν := by
    have hcb : 1 ≤ mixedSmallClusterBound S ν := by
      dsimp [mixedSmallClusterBound]
      omega
    omega
  have hlead : ‖fastSlotAt g z (.leadInverse 0) trivial‖ ≤ 1 := by
    simpa [fastSlotAt] using hslot1 _
  have hleadO : ‖fastSlotAt g z (.leadInverse 1) trivial‖ ≤ 1 := by
    simpa [fastSlotAt] using hslot1 _
  have hbase0 : ‖(g.leadingCoeff 0 : ℂ) * (1 + smallTheta g 0 z)‖ ≤
      g.leadingCoeff 0 * (5 / 4) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA0]
    exact mul_le_mul_of_nonneg_left hhigh0 hA0.le
  have hden1 : ‖(g.leadingCoeff 1 : ℂ) * (1 + smallTheta g 1 z)‖ ≥
      g.leadingCoeff 1 * (3 / 4) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA1, ge_iff_le]
    exact mul_le_mul_of_nonneg_left hlow1 hA1.le
  have hden1pos : (g.leadingCoeff 1 : ℂ) * (1 + smallTheta g 1 z) ≠ 0 := by
    intro hzero
    have hnorm := hden1
    rw [hzero, norm_zero] at hnorm
    nlinarith [hA1]
  have hinv : ‖((g.leadingCoeff 1 : ℂ) * (1 + smallTheta g 1 z))⁻¹‖ ≤
      4 / (3 * g.leadingCoeff 1) := by
    rw [norm_inv]
    have hlow : 0 < g.leadingCoeff 1 * (3 / 4) := by positivity
    calc
      ‖(g.leadingCoeff 1 : ℂ) * (1 + smallTheta g 1 z)‖⁻¹ ≤
          (g.leadingCoeff 1 * (3 / 4))⁻¹ := inv_anti₀ hlow hden1
      _ = 4 / (3 * g.leadingCoeff 1) := by
        rw [mul_inv, inv_div]
        ring
  have hthird : ‖((g.leadingCoeff 1 : ℂ) * (1 + smallTheta g 1 z))⁻¹ *
      fastSlotAt g z (.leadInverse 1) trivial‖ ≤
      (4 / (3 * g.leadingCoeff 1)) * (2 * κ.slot) := by
    calc
      ‖((g.leadingCoeff 1 : ℂ) * (1 + smallTheta g 1 z))⁻¹ *
          fastSlotAt g z (.leadInverse 1) trivial‖ =
          ‖((g.leadingCoeff 1 : ℂ) * (1 + smallTheta g 1 z))⁻¹‖ *
            ‖fastSlotAt g z (.leadInverse 1) trivial‖ := by rw [norm_mul]
      _ ≤ (4 / (3 * g.leadingCoeff 1)) * ‖fastSlotAt g z (.leadInverse 1) trivial‖ :=
        mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      _ ≤ (4 / (3 * g.leadingCoeff 1)) * (2 * κ.slot) :=
        mul_le_mul_of_nonneg_left (by simpa [fastSlotAt] using hz _) (by positivity)
  simp only [smallClockPrefactor, otherMixedClock]
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  have hfirst : ‖(g.leadingCoeff 0 : ℂ) * (1 + smallTheta g 0 z)‖ ^
      (l + mixedSmallInverseShift S ν) ≤
      (max 1 (g.leadingCoeff 0 * (5 / 4))) ^
        (mixedSmallClusterBound S ν + mixedSmallInverseShift S ν) :=
    (smallPrefix_pow_le_max _ _ _ (norm_nonneg _) hexp).trans
      (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _))
        (max_le_max le_rfl hbase0) _)
  have hmiddle : ‖fastSlotAt g z (.leadInverse 0) trivial‖ ^
      (smallLeadPower S ν - (l + mixedSmallInverseShift S ν)) ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) hlead
  have hlast : ‖((g.leadingCoeff 1 : ℂ) * (1 + smallTheta g 1 z))⁻¹ *
      fastSlotAt g z (.leadInverse 1) trivial‖ ^ mixedSmallInverseShift S ν ≤
      (max 1 ((4 / (3 * g.leadingCoeff 1)) * (2 * κ.slot))) ^
        mixedSmallInverseShift S ν :=
    (smallPrefix_pow_le_max _ _ _ (norm_nonneg _) le_rfl).trans
      (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _))
        (max_le_max le_rfl hthird) _)
  calc
    ‖(g.leadingCoeff 0 : ℂ) * (1 + smallTheta g 0 z)‖ ^
        (l + mixedSmallInverseShift S ν) *
      ‖fastSlotAt g z (.leadInverse 0) trivial‖ ^
        (smallLeadPower S ν - (l + mixedSmallInverseShift S ν)) *
      ‖((g.leadingCoeff 1 : ℂ) * (1 + smallTheta g 1 z))⁻¹ *
        fastSlotAt g z (.leadInverse 1) trivial‖ ^ mixedSmallInverseShift S ν ≤
      (max 1 (g.leadingCoeff 0 * (5 / 4))) ^
          (mixedSmallClusterBound S ν + mixedSmallInverseShift S ν) * 1 *
        (max 1 ((4 / (3 * g.leadingCoeff 1)) * (2 * κ.slot))) ^
          mixedSmallInverseShift S ν := by
        gcongr
    _ = smallPrefix_prefBound g κ ν := by
      dsimp [smallPrefix_prefBound]
      ring

private def smallPrefix_coefficientCompactSet (G : MixedTreeCoefficients S) :
    Set (MixedCoefficientPoint S) :=
  Metric.closedBall (0 : ComplexSpace S.left.count)
      (3 / 4 * (2 * G.amplitude / (64 * mixedContourBase (mixedRoomData S)))) ×ˢ
    (Metric.closedBall (0 : ComplexSpace S.right.count)
        (3 / 4 * (2 * G.amplitude / (64 * mixedContourBase (mixedRoomData S)))) ×ˢ
      (Metric.closedBall (S.stateCenter : ℂ)
          (3 / 4 * (2 * G.inputRadius / (64 * mixedContourBase (mixedRoomData S)))) ×ˢ
        Metric.closedBall (complexify S.parameterCenter)
          (3 / 4 * (2 * G.parameterRadius / (64 * mixedContourBase (mixedRoomData S))))))

private theorem smallPrefix_coefficient_shift_mem {G : MixedTreeCoefficients S}
    (pt v : MixedCoefficientPoint S) (ρ : ℝ)
    (hpt : pt ∈ mixedSmallCoefficientRoom G (128 * mixedContourBase (mixedRoomData S)))
    (hv : ‖v‖ ≤ ρ)
    (hA : ρ ≤ (2 * G.amplitude / (64 * mixedContourBase (mixedRoomData S))) / 8)
    (hI : ρ ≤ (2 * G.inputRadius / (64 * mixedContourBase (mixedRoomData S))) / 8)
    (hP : ρ ≤ (2 * G.parameterRadius / (64 * mixedContourBase (mixedRoomData S))) / 8) :
    pt + v ∈ smallPrefix_coefficientCompactSet G := by
  let β := mixedContourBase (mixedRoomData S)
  let rA := 2 * G.amplitude / (64 * β)
  let rI := 2 * G.inputRadius / (64 * β)
  let rP := 2 * G.parameterRadius / (64 * β)
  have hβ : 0 < β := lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
  have hrA : 0 < rA := by
    dsimp [rA]
    exact div_pos (mul_pos (by norm_num) G.amplitude_positive) (mul_pos (by norm_num) hβ)
  have hrI : 0 < rI := by
    dsimp [rI]
    exact div_pos (mul_pos (by norm_num) G.input_positive) (mul_pos (by norm_num) hβ)
  have hrP : 0 < rP := by
    dsimp [rP]
    exact div_pos (mul_pos (by norm_num) G.parameter_positive) (mul_pos (by norm_num) hβ)
  have hpt' : pt ∈ mixedCoefficientBox S
      (2 * G.amplitude / (128 * β)) (2 * G.inputRadius / (128 * β))
      (2 * G.parameterRadius / (128 * β)) := by
    simpa [mixedSmallCoefficientRoom, β] using hpt
  simp only [mixedCoefficientBox, Set.mem_setOf_eq] at hpt'
  rcases hpt' with ⟨hpa, hpb, hpi, hpp⟩
  have hAeq : 2 * G.amplitude / (128 * β) = rA / 2 := by
    dsimp [rA]
    field_simp [ne_of_gt hβ]
    ring
  have hIeq : 2 * G.inputRadius / (128 * β) = rI / 2 := by
    dsimp [rI]
    field_simp [ne_of_gt hβ]
    ring
  have hPeq : 2 * G.parameterRadius / (128 * β) = rP / 2 := by
    dsimp [rP]
    field_simp [ne_of_gt hβ]
    ring
  have hpa' : ‖pt.1‖ < rA / 2 := by rw [← hAeq]; exact hpa
  have hpb' : ‖pt.2.1‖ < rA / 2 := by rw [← hAeq]; exact hpb
  have hpi' : ‖pt.2.2.1 - S.stateCenter‖ < rI / 2 := by rw [← hIeq]; exact hpi
  have hpp' : ‖pt.2.2.2 - complexify S.parameterCenter‖ < rP / 2 := by rw [← hPeq]; exact hpp
  have hA' : ρ ≤ rA / 8 := by simpa [rA, β] using hA
  have hI' : ρ ≤ rI / 8 := by simpa [rI, β] using hI
  have hP' : ρ ≤ rP / 8 := by simpa [rP, β] using hP
  have hvA : ‖v.1‖ ≤ ρ := (norm_fst_le v).trans hv
  have hvB : ‖v.2.1‖ ≤ ρ :=
    ((norm_fst_le v.2).trans (norm_snd_le v)).trans hv
  have hvI : ‖v.2.2.1‖ ≤ ρ :=
    ((norm_fst_le v.2.2).trans (norm_snd_le v.2)).trans ((norm_snd_le v).trans hv)
  have hvP : ‖v.2.2.2‖ ≤ ρ :=
    ((norm_snd_le v.2.2).trans (norm_snd_le v.2)).trans ((norm_snd_le v).trans hv)
  have hAout : ‖(pt + v).1‖ ≤ 3 / 4 * rA := by
    have hsum := norm_add_le pt.1 v.1
    have hsum' : ‖pt.1‖ + ‖v.1‖ ≤ rA / 2 + rA / 8 := by
      nlinarith [hpa'.le, hvA, hA']
    have hnorm : ‖(pt + v).1‖ ≤ ‖pt.1‖ + ‖v.1‖ := by simpa using hsum
    nlinarith
  have hBout : ‖(pt + v).2.1‖ ≤ 3 / 4 * rA := by
    have hsum := norm_add_le pt.2.1 v.2.1
    have hnorm : ‖(pt + v).2.1‖ ≤ ‖pt.2.1‖ + ‖v.2.1‖ := by simpa using hsum
    nlinarith [hpb'.le, hvB, hA']
  have hIout : ‖(pt + v).2.2.1 - S.stateCenter‖ ≤ 3 / 4 * rI := by
    have hsum := norm_add_le (pt.2.2.1 - S.stateCenter) v.2.2.1
    have heq : (pt + v).2.2.1 - S.stateCenter =
        (pt.2.2.1 - S.stateCenter) + v.2.2.1 := by
      change (pt.2.2.1 + v.2.2.1) - S.stateCenter = _
      ring
    rw [heq]
    nlinarith [hpi'.le, hvI, hI']
  have hPout : ‖(pt + v).2.2.2 - complexify S.parameterCenter‖ ≤ 3 / 4 * rP := by
    have hsum := norm_add_le (pt.2.2.2 - complexify S.parameterCenter) v.2.2.2
    have heq : (pt + v).2.2.2 - complexify S.parameterCenter =
        (pt.2.2.2 - complexify S.parameterCenter) + v.2.2.2 := by
      change (pt.2.2.2 + v.2.2.2) - complexify S.parameterCenter = _
      ring
    rw [heq]
    nlinarith [hpp'.le, hvP, hP']
  change (pt + v).1 ∈ Metric.closedBall 0 (3 / 4 * rA) ∧
    (pt + v).2.1 ∈ Metric.closedBall 0 (3 / 4 * rA) ∧
      (pt + v).2.2.1 ∈ Metric.closedBall (S.stateCenter : ℂ) (3 / 4 * rI) ∧
        (pt + v).2.2.2 ∈ Metric.closedBall (complexify S.parameterCenter) (3 / 4 * rP)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact hAout
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact hBout
  · rw [Metric.mem_closedBall, dist_eq_norm]
    exact hIout
  · rw [Metric.mem_closedBall, dist_eq_norm]
    exact hPout

private theorem smallPrefix_coefficientCompactSet_sub_room (G : MixedTreeCoefficients S) :
    smallPrefix_coefficientCompactSet G ⊆
      mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) := by
  intro pt hpt
  let β := mixedContourBase (mixedRoomData S)
  let rA := 2 * G.amplitude / (64 * β)
  let rI := 2 * G.inputRadius / (64 * β)
  let rP := 2 * G.parameterRadius / (64 * β)
  have hβ : 0 < β := lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
  have hrA : 0 < rA := by
    dsimp [rA]
    exact div_pos (mul_pos (by norm_num) G.amplitude_positive) (mul_pos (by norm_num) hβ)
  have hrI : 0 < rI := by
    dsimp [rI]
    exact div_pos (mul_pos (by norm_num) G.input_positive) (mul_pos (by norm_num) hβ)
  have hrP : 0 < rP := by
    dsimp [rP]
    exact div_pos (mul_pos (by norm_num) G.parameter_positive) (mul_pos (by norm_num) hβ)
  simp only [smallPrefix_coefficientCompactSet, Set.mem_prod] at hpt
  rcases hpt with ⟨ha, hb, hi, hp⟩
  have ha' : ‖pt.1‖ ≤ 3 / 4 * rA := by
    simpa [Metric.mem_closedBall, dist_zero_right, rA, β] using ha
  have hb' : ‖pt.2.1‖ ≤ 3 / 4 * rA := by
    simpa [Metric.mem_closedBall, dist_zero_right, rA, β] using hb
  have hi' : ‖pt.2.2.1 - S.stateCenter‖ ≤ 3 / 4 * rI := by
    simpa [Metric.mem_closedBall, dist_eq_norm, rI, β] using hi
  have hp' : ‖pt.2.2.2 - complexify S.parameterCenter‖ ≤ 3 / 4 * rP := by
    simpa [Metric.mem_closedBall, dist_eq_norm, rP, β] using hp
  simp only [mixedSmallCoefficientRoom, mixedCoefficientBox, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [rA, rI, rP, β] at * <;> nlinarith

private theorem smallPrefix_jet_analytic
    (f : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ) (word : List (Fin a))
    {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (mixedOutputJet C f word) U := by
  induction word generalizing f with
  | nil => exact hf
  | cons j rest ih =>
      have hrest := ih f hf
      have hderiv := hrest.fderiv_of_isOpen hU
      have happly : AnalyticOnNhd ℂ
          ((ContinuousLinearMap.apply ℂ ℂ (mixedDirection (C.layout (Pi.single j 1)))) ∘
            (fderiv ℂ (mixedOutputJet C f rest))) U :=
        (ContinuousLinearMap.apply ℂ ℂ (mixedDirection (C.layout (Pi.single j 1)))).comp_analyticOnNhd hderiv
      simpa [mixedOutputJet, Function.comp_def] using happly

private theorem smallPrefix_norm_fderiv_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : V → ℂ} {R M : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R))
    (hb : ∀ x ∈ Metric.ball (0 : V) R, ‖f x‖ ≤ M) :
    ∀ x ∈ Metric.ball (0 : V) (R / 3), ‖fderiv ℂ f x‖ ≤ 3 * M / R := by
  have hM : 0 ≤ M := by
    have h0 : (0 : V) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
    exact (norm_nonneg (f 0)).trans (hb 0 h0)
  have hball : Metric.closedBall (0 : V) (2 * (R / 3)) ⊆ Metric.ball 0 R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [hR]
  intro x hx
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  by_cases hv : v = 0
  · simp [hv]
  let r : ℝ := (R / 3) / ‖v‖
  have hr : 0 < r := div_pos (by positivity) (norm_pos_iff.mpr hv)
  have hcurve (t : ℂ) (ht : t ∈ closure (Metric.ball (0 : ℂ) r)) :
      x + t • v ∈ Metric.ball (0 : V) R := by
    have ht' : ‖t‖ ≤ r := by
      rw [closure_ball _ hr.ne', Metric.mem_closedBall, dist_zero_right] at ht
      exact ht
    have htv : ‖t • v‖ ≤ R / 3 := by
      rw [norm_smul]
      calc
        ‖t‖ * ‖v‖ ≤ r * ‖v‖ := mul_le_mul_of_nonneg_right ht' (norm_nonneg _)
        _ = R / 3 := by dsimp [r]; field_simp [ne_of_gt (norm_pos_iff.mpr hv)]
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx' : ‖x‖ < R / 3 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    calc
      ‖x + t • v‖ ≤ ‖x‖ + ‖t • v‖ := norm_add_le _ _
      _ ≤ R / 3 + R / 3 := add_le_add hx'.le htv
      _ = 2 * (R / 3) := by ring
  let g : ℂ → ℂ := fun t => f (x + t • v)
  have hinner : Differentiable ℂ (fun t : ℂ => x + t • v) := by fun_prop
  have hgdiffcl : DifferentiableOn ℂ g (closure (Metric.ball (0 : ℂ) r)) := by
    intro t ht
    exact ((hf _ (hcurve t ht)).differentiableAt.comp t hinner.differentiableAt).differentiableWithinAt
  have hgC : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) r) := hgdiffcl.diffContOnCl
  have hsphere : ∀ t ∈ Metric.sphere (0 : ℂ) r, ‖g t‖ ≤ M := by
    intro t ht
    have ht' : t ∈ closure (Metric.ball (0 : ℂ) r) := by
      rw [closure_ball _ hr.ne']
      exact Metric.sphere_subset_closedBall ht
    exact hb _ (hcurve t ht')
  have hderiv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hgC hsphere
  have houter : DifferentiableAt ℂ f x := by
    apply (hf x ?_).differentiableAt
    rw [Metric.mem_ball, dist_zero_right]
    have hx' : ‖x‖ < R / 3 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    linarith [hR]
  have houter' : DifferentiableAt ℂ f (x + (0 : ℂ) • v) := by simpa using houter
  have hchain := fderiv_comp_deriv (l := f) (f := fun t : ℂ => x + t • v) (x := (0 : ℂ))
    houter' hinner.differentiableAt
  have hinnerderiv : deriv (fun t : ℂ => x + t • v) 0 = v := by
    rw [deriv_const_add, deriv_smul_const differentiableAt_id]
    simp
  have hchain' : deriv (fun t : ℂ => f (x + t • v)) 0 = fderiv ℂ f x v := by
    simpa [Function.comp_def, hinnerderiv] using hchain
  have hderiv' : ‖fderiv ℂ f x v‖ ≤ M / r := by
    calc
      ‖fderiv ℂ f x v‖ = ‖deriv (fun t : ℂ => f (x + t • v)) 0‖ := by rw [← hchain']
      _ = ‖deriv g 0‖ := by simp [g]
      _ ≤ M / r := hderiv
  have hrw : M / r = (3 * M / R) * ‖v‖ := by
    dsimp [r]
    field_simp [ne_of_gt hR, ne_of_gt (norm_pos_iff.mpr hv)]
  calc
    ‖fderiv ℂ f x v‖ ≤ M / r := hderiv'
    _ = (3 * M / R) * ‖v‖ := hrw

private def smallPrefix_jetBoundConstant (C : MixedCertificate K S) :
    List (Fin a) → ℝ → ℝ → ℝ
  | [], _ρ, M => max M 0
  | j :: rest, ρ, M =>
      3 * smallPrefix_jetBoundConstant C rest ρ M /
        (ρ / (3 : ℝ) ^ rest.length) *
          ‖mixedDirection (C.layout (Pi.single j 1))‖

private theorem smallPrefix_jet_bound
    (word : List (Fin a)) (f : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    (ρ M : ℝ) (hρ : 0 < ρ)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ))
    (hb : ∀ x ∈ Metric.ball (0 : ((ℂ × ℂ) × MixedCoefficientPoint S)) ρ, ‖f x‖ ≤ M) :
    ∀ x ∈ Metric.ball (0 : ((ℂ × ℂ) × MixedCoefficientPoint S))
        (ρ / (3 : ℝ) ^ word.length),
      ‖mixedOutputJet C f word x‖ ≤ smallPrefix_jetBoundConstant C word ρ M := by
  induction word generalizing f ρ M with
  | nil =>
      intro x hx
      have hx' : x ∈ Metric.ball (0 : ((ℂ × ℂ) × MixedCoefficientPoint S)) ρ := by simpa using hx
      exact (hb x hx').trans (le_max_left M 0)
  | cons j rest ih =>
      have hM₁ := ih (f := f) (ρ := ρ) (M := M) (hρ := hρ) (hf := hf) (hb := hb)
      let M₁ := smallPrefix_jetBoundConstant C rest ρ M
      let r : ℝ := ρ / (3 : ℝ) ^ rest.length
      have hr : 0 < r := div_pos hρ (by positivity)
      have hG : AnalyticOnNhd ℂ (mixedOutputJet C f rest) (Metric.ball 0 r) := by
        exact (smallPrefix_jet_analytic f rest (U := Metric.ball 0 ρ) Metric.isOpen_ball hf).mono (by
          intro x hx
          rw [Metric.mem_ball, dist_zero_right] at hx ⊢
          have hden : (1 : ℝ) ≤ (3 : ℝ) ^ rest.length := one_le_pow₀ (by norm_num)
          have hr' : r ≤ ρ := by dsimp [r]; exact div_le_self hρ.le hden
          exact lt_of_lt_of_le hx hr')
      have hGbound : ∀ x ∈ Metric.ball
          (0 : ((ℂ × ℂ) × MixedCoefficientPoint S)) r,
          ‖mixedOutputJet C f rest x‖ ≤ M₁ := by
        intro x hx
        have hx' : x ∈ Metric.ball (0 : ((ℂ × ℂ) × MixedCoefficientPoint S))
            (ρ / (3 : ℝ) ^ rest.length) := by
          simpa [r] using hx
        exact hM₁ x hx'
      have hderiv := smallPrefix_norm_fderiv_le hr hG hGbound
      let e := mixedDirection (C.layout (Pi.single j 1))
      let M₂ := 3 * M₁ / r * ‖e‖
      have hradius : ρ / (3 : ℝ) ^ (rest.length + 1) = r / 3 := by
        dsimp [r]
        rw [pow_succ]
        ring
      intro x hx
      have hx' : x ∈ Metric.ball (0 : ((ℂ × ℂ) × MixedCoefficientPoint S)) (r / 3) := by
        simpa [hradius] using hx
      rw [mixedOutputJet]
      change ‖fderiv ℂ (mixedOutputJet C f rest) x e‖ ≤ M₂
      calc
        ‖fderiv ℂ (mixedOutputJet C f rest) x e‖ ≤
            ‖fderiv ℂ (mixedOutputJet C f rest) x‖ * ‖e‖ :=
              (fderiv ℂ (mixedOutputJet C f rest) x).le_opNorm e
        _ ≤ (3 * M₁ / r) * ‖e‖ :=
              mul_le_mul_of_nonneg_right (hderiv x hx') (norm_nonneg _)
        _ = M₂ := rfl

private theorem smallPrefix_jetBoundConstant_nonneg (word : List (Fin a)) (ρ M : ℝ)
    (hρ : 0 < ρ) (hM : 0 ≤ M) :
    0 ≤ smallPrefix_jetBoundConstant C word ρ M := by
  induction word with
  | nil =>
      dsimp [smallPrefix_jetBoundConstant]
      exact le_max_right _ _
  | cons j rest ih =>
      dsimp [smallPrefix_jetBoundConstant]
      have hr : 0 < ρ / (3 : ℝ) ^ rest.length := div_pos hρ (by positivity)
      have hdir : 0 ≤ ‖mixedDirection (C.layout (Pi.single j 1))‖ := norm_nonneg _
      have hrec : 0 ≤ smallPrefix_jetBoundConstant C rest ρ M := ih
      positivity

/-- A correction of size at most `1/4` cannot cancel the constant term.
Source: `08-mixed.tex:105–111`. -/
private theorem smallPrefix_correction_ne_zero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (hz : ∀ t, ‖z t‖ ≤ 2 * κ.slot) (c : Fin 2) :
    (1 : ℂ) + smallTheta g c z ≠ 0 := by
  intro h0
  have hθ := smallPrefix_theta_le g κ z hz c
  have h1 : smallTheta g c z = -1 := by linear_combination h0
  rw [h1, norm_neg, norm_one] at hθ
  norm_num at hθ

/-- The ratio unit on the doubled chart ball is above `2048` cutoffs.
Source: `08-mixed.tex:120–126,1166–1183`. -/
private theorem smallPrefix_unit_room {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) (w : ComplexSpace n)
    (hw : w ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius)) :
    2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) w‖ := by
  have hstrong := smallPrefix_unit_floor g κ w hw
  have h4096 : 4096 * κ.cutoff ≤ ‖g.ratioUnit (fastExtension D) w‖ :=
    le_trans κ.cutoff_small hstrong
  have hlt : 2048 * κ.cutoff < 4096 * κ.cutoff := by nlinarith [κ.cutoff_pos]
  exact lt_of_lt_of_le hlt h4096

private theorem smallPrefix_baseBound_nonneg {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (ν : ℝ) :
    0 ≤ smallPrefix_baseBound g G I κ ν := by
  have hA0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hA1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hβ : 0 < mixedContourBase (mixedRoomData S) :=
    lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
  have hG : 0 ≤ geometricGevreyBound
      (mixedSmallGevreyData G (64 * mixedContourBase (mixedRoomData S)) I.disks I.actual ν) :=
    (geometricGevrey_parameter_facts _).bound_positive.le
  have hslot : 0 < κ.slot := κ.slot_pos
  have hinput : 0 < G.inputRadius := G.input_positive
  dsimp [smallPrefix_baseBound, smallPrefix_prefBound]
  positivity

set_option maxHeartbeats 10000000 in
/-- On the doubled slot polydisc the stage-`true` value is at most the fixed base bound.
Source: `08-mixed.tex:691–705,755–768,1166–1183`. -/
private theorem smallPrefix_baseValue_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (pt : MixedCoefficientPoint S)
    (hslot : ∀ t, ‖y.1 t‖ ≤ 2 * κ.slot)
    (hpt : pt ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)))
    (hJ : (fastGevreyDegree κ.gevrey p : ℝ) *
        ‖smallInverseRatio g (fastExtension D) y‖ ≤
      geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio) :
    ‖smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν true p y pt‖ ≤
      smallPrefix_baseBound g G I κ ν := by
  classical
  let β := mixedContourBase (mixedRoomData S)
  let rI := 2 * G.inputRadius / (64 * β)
  let freeBound := ‖(S.stateCenter : ℂ)‖ + rI
  let pref := smallPrefix_prefBound g κ ν
  let gev := geometricGevreyBound
    (mixedSmallGevreyData G (64 * β) I.disks I.actual ν)
  let sumBound := (mixedSmallClusterBound S ν : ℝ) * pref * gev
  have hDlt : ‖fastSlotAt g y.1 .shift trivial‖ < 1 / 2 := by
    have hz : ‖fastSlotAt g y.1 .shift trivial‖ ≤ 2 * κ.slot := by
      simpa [fastSlotAt] using hslot _
    have hs : 2 * κ.slot ≤ 1 / 8 := by nlinarith [κ.slot_le]
    exact lt_of_le_of_lt (le_trans hz hs) (by norm_num)
  have hstate : ‖pt.2.2.1‖ ≤ freeBound := by
    have hbox : pt ∈ mixedCoefficientBox S
        (2 * G.amplitude / (64 * β)) rI (2 * G.parameterRadius / (64 * β)) := by
      simpa [mixedSmallCoefficientRoom, β, rI] using hpt
    simp only [mixedCoefficientBox, Set.mem_setOf_eq] at hbox
    have hi : ‖pt.2.2.1 - (S.stateCenter : ℂ)‖ < rI := hbox.2.2.1
    have heq : pt.2.2.1 = (pt.2.2.1 - (S.stateCenter : ℂ)) + (S.stateCenter : ℂ) := by abel
    rw [heq]
    have hle := norm_add_le (pt.2.2.1 - (S.stateCenter : ℂ)) ((S.stateCenter : ℂ))
    exact le_of_lt (lt_of_le_of_lt hle (by nlinarith [hi]))
  have hfree : ‖smallFreeTerm S ν (fastSlotAt g y.1 .shift trivial) pt‖ ≤ freeBound := by
    by_cases hν0 : ν = 0
    · cases hd : S.damped with
      | false =>
          simp [smallFreeTerm, hν0, hd]
          exact hstate
      | true =>
          simp [smallFreeTerm, hν0, hd]
          have hDv : ‖fastSlotAt g y.1 .shift trivial‖ ≤ 1 := by
            have hz : ‖fastSlotAt g y.1 .shift trivial‖ ≤ 2 * κ.slot := by
              simpa [fastSlotAt] using hslot _
            nlinarith [κ.slot_le, hz]
          have hpow : ‖fastSlotAt g y.1 .shift trivial‖ ^ mixedRateDenominator S ≤ 1 :=
            pow_le_one₀ (norm_nonneg _) hDv
          calc ‖fastSlotAt g y.1 .shift trivial‖ ^ mixedRateDenominator S * ‖pt.2.2.1‖
              ≤ 1 * ‖pt.2.2.1‖ :=
                mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
            _ = ‖pt.2.2.1‖ := one_mul _
            _ ≤ freeBound := hstate
    · simp [smallFreeTerm, hν0, norm_zero]
      exact (norm_nonneg pt.2.2.1).trans hstate
  have hcf : ‖smallChargeFactor g ν y.1‖ ≤ 1 := by
    by_cases hν0 : ν = 0
    · simp [smallChargeFactor, hν0, norm_one]
    · have hz : ‖fastSlotAt g y.1 .charge trivial‖ ≤ 2 * κ.slot := by
        simpa [fastSlotAt] using hslot _
      have h1 : ‖fastSlotAt g y.1 .charge trivial‖ ≤ 1 := by nlinarith [κ.slot_le, hz]
      simpa [smallChargeFactor, hν0] using h1
  have hpref0 : 0 ≤ pref := by
    have hA0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
    have hA1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
    dsimp [pref, smallPrefix_prefBound]
    positivity
  have hsum : ‖∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
      smallClockPrefactor g ν l y.1 *
        mixedSmallFullPolynomial S ν l (fastGevreyDegree κ.gevrey p)
          (smallInverseRatio g (fastExtension D) y,
            (fastSlotAt g y.1 .shift trivial, pt))‖ ≤ sumBound := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ l ∈ Finset.range (mixedSmallClusterBound S ν),
        ‖smallClockPrefactor g ν l y.1 *
            mixedSmallFullPolynomial S ν l (fastGevreyDegree κ.gevrey p)
              (smallInverseRatio g (fastExtension D) y,
                (fastSlotAt g y.1 .shift trivial, pt))‖ ≤ pref * gev := by
      intro l hl
      rw [norm_mul]
      have hl' : l < mixedSmallClusterBound S ν := Finset.mem_range.mp hl
      have hyD : (fastSlotAt g y.1 .shift trivial, pt) ∈
          mixedSmallDampingRoom G (64 * β) := by
        simp only [mixedSmallDampingRoom, Set.mem_setOf_eq, β]
        exact ⟨hDlt, hpt⟩
      exact mul_le_mul
        (smallPrefix_clockPrefactor_le g κ ν l hl' y.1 hslot)
        (smallFullPolynomial_norm_le I ν hν l (fastSlotAt g y.1 .shift trivial, pt) hyD
          (smallInverseRatio g (fastExtension D) y) (fastGevreyDegree κ.gevrey p) hJ)
        (norm_nonneg _) hpref0
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp [sumBound]
    exact le_of_eq (by ac_rfl)
  by_cases hcharge : ν ∈ smallChargeSet S
  · have hval : smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν true p y pt =
        smallFreeTerm S ν (fastSlotAt g y.1 .shift trivial) pt +
          smallChargeFactor g ν y.1 * ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
            smallClockPrefactor g ν l y.1 *
              mixedSmallFullPolynomial S ν l (fastGevreyDegree κ.gevrey p)
                (smallInverseRatio g (fastExtension D) y,
                  (fastSlotAt g y.1 .shift trivial, pt)) := by
      simp [smallBaseValueAt, hcharge]
    rw [hval]
    calc ‖smallFreeTerm S ν (fastSlotAt g y.1 .shift trivial) pt +
          smallChargeFactor g ν y.1 * ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
            smallClockPrefactor g ν l y.1 *
              mixedSmallFullPolynomial S ν l (fastGevreyDegree κ.gevrey p)
                (smallInverseRatio g (fastExtension D) y,
                  (fastSlotAt g y.1 .shift trivial, pt))‖
        ≤ ‖smallFreeTerm S ν (fastSlotAt g y.1 .shift trivial) pt‖ +
          ‖smallChargeFactor g ν y.1 *
            ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
              smallClockPrefactor g ν l y.1 *
                mixedSmallFullPolynomial S ν l (fastGevreyDegree κ.gevrey p)
                  (smallInverseRatio g (fastExtension D) y,
                    (fastSlotAt g y.1 .shift trivial, pt))‖ := norm_add_le _ _
      _ ≤ freeBound + ‖smallChargeFactor g ν y.1‖ *
          ‖∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
            smallClockPrefactor g ν l y.1 *
              mixedSmallFullPolynomial S ν l (fastGevreyDegree κ.gevrey p)
                (smallInverseRatio g (fastExtension D) y,
                  (fastSlotAt g y.1 .shift trivial, pt))‖ := by
            gcongr
            exact norm_mul_le _ _
      _ ≤ freeBound + 1 * sumBound := by
            gcongr
      _ = freeBound + sumBound := by ring
      _ = smallPrefix_baseBound g G I κ ν := by
            dsimp [freeBound, rI, β, sumBound, pref, gev, smallPrefix_baseBound]
  · have hval : smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν true p y pt = 0 := by
      simp [smallBaseValueAt, hcharge]
    rw [hval, norm_zero]
    exact smallPrefix_baseBound_nonneg g G I κ ν

private theorem smallPrefix_exp_shift_norm_le (s r : ℝ) (z : ℂ) (hz : ‖z‖ ≤ r) :
    ‖Complex.exp (-(s : ℂ) * z)‖ ≤ Real.exp (|s| * r) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc (-(s : ℂ) * z).re ≤ ‖-(s : ℂ) * z‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ = |s| * ‖z‖ := by rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |s| * r := mul_le_mul_of_nonneg_left hz (abs_nonneg s)

private theorem smallPrefix_exp_add_le (a b ρ : ℝ) (u v : ℂ)
    (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ ≤ ρ) :
    ‖Complex.exp ((a : ℂ) * u + (b : ℂ) * v)‖ ≤ Real.exp ((|a| + |b|) * ρ) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hre : ((a : ℂ) * u + (b : ℂ) * v).re ≤ ‖(a : ℂ) * u + (b : ℂ) * v‖ :=
    (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hsplit : ‖(a : ℂ) * u + (b : ℂ) * v‖ ≤ |a| * ‖u‖ + |b| * ‖v‖ := by
    calc ‖(a : ℂ) * u + (b : ℂ) * v‖ ≤ ‖(a : ℂ) * u‖ + ‖(b : ℂ) * v‖ := norm_add_le _ _
      _ = |a| * ‖u‖ + |b| * ‖v‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs]
  have ha : |a| * ‖u‖ ≤ |a| * ρ := mul_le_mul_of_nonneg_left hu (abs_nonneg a)
  have hb : |b| * ‖v‖ ≤ |b| * ρ := mul_le_mul_of_nonneg_left hv (abs_nonneg b)
  calc ((a : ℂ) * u + (b : ℂ) * v).re ≤ |a| * ‖u‖ + |b| * ‖v‖ := hre.trans hsplit
    _ ≤ |a| * ρ + |b| * ρ := add_le_add ha hb
    _ = (|a| + |b|) * ρ := by ring

set_option maxHeartbeats 10000000 in
/-- Shifting the two clocks by at most `ρ` keeps a `7/4` slot tuple strictly inside the doubled polydisc.
Source: `08-mixed.tex:105–127,1130–1135`. -/
private theorem smallPrefix_slotShift_norm_lt_two {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) (ν ρ B : ℝ)
    (hρ : 0 ≤ ρ)
    (hBpair : |fastChargeWeight ν| +
      |(mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)| ≤ B)
    (hBω : |(smallOmega S : ℝ)| ≤ B)
    (hfactor : (1 + ρ) * Real.exp (B * ρ) < 8 / 7)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (hz : ∀ t, ‖z t‖ ≤ 7 / 4 * κ.slot)
    (v : ℂ × ℂ) (hv : ∀ c, ‖fastClockShift v c‖ ≤ ρ) :
    ∀ t, ‖smallSlotShift g ν v z t‖ < 2 * κ.slot := by
  intro t
  have hA : 0 < 7 / 4 * κ.slot := mul_pos (by norm_num) κ.slot_pos
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hBω
  have hcharge : ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v 0 +
      ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v 1)‖ ≤
      Real.exp (B * ρ) := by
    have hpair : |-(fastChargeWeight ν)| +
        |(mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)| ≤ B := by
      simpa [abs_neg] using hBpair
    calc ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v 0 +
          ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v 1)‖
        ≤ Real.exp ((|-(fastChargeWeight ν)| +
            |(mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)|) * ρ) := by
          simpa using smallPrefix_exp_add_le (-(fastChargeWeight ν))
            ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) ρ
            (fastClockShift v 0) (fastClockShift v 1) (hv 0) (hv 1)
      _ ≤ Real.exp (B * ρ) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpair hρ)
  have hshift : ‖Complex.exp (-((smallOmega S : ℝ) : ℂ) * fastClockShift v 1)‖ ≤
      Real.exp (B * ρ) := by
    calc ‖Complex.exp (-((smallOmega S : ℝ) : ℂ) * fastClockShift v 1)‖
        ≤ Real.exp (|(smallOmega S : ℝ)| * ρ) :=
          smallPrefix_exp_shift_norm_le _ _ _ (hv 1)
      _ ≤ Real.exp (B * ρ) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hBω hρ)
  have hshiftTerm : ‖fastSlotAt g z .shift trivial‖ ≤ 7 / 4 * κ.slot := by
    simpa [fastSlotAt] using hz _
  have hlead (c : Fin 2) : ‖fastSlotAt g z (.leadInverse c) (by trivial)‖ ≤ 7 / 4 * κ.slot := by
    simpa [fastSlotAt] using hz _
  have hordinary : ‖(z t + fastClockShift v 1 * fastSlotAt g z .shift trivial) *
      Complex.exp (-((smallOmega S : ℝ) : ℂ) * fastClockShift v 1)‖ < 2 * κ.slot := by
    rw [norm_mul]
    have hsum : ‖z t + fastClockShift v 1 * fastSlotAt g z .shift trivial‖ ≤
        (1 + ρ) * (7 / 4 * κ.slot) := by
      calc ‖z t + fastClockShift v 1 * fastSlotAt g z .shift trivial‖
          ≤ ‖z t‖ + ‖fastClockShift v 1 * fastSlotAt g z .shift trivial‖ := norm_add_le _ _
        _ ≤ 7 / 4 * κ.slot + ρ * (7 / 4 * κ.slot) := by
          gcongr
          · exact hz t
          · rw [norm_mul]
            exact mul_le_mul (hv 1) hshiftTerm (norm_nonneg _) hρ
        _ = (1 + ρ) * (7 / 4 * κ.slot) := by ring
    calc ‖z t + fastClockShift v 1 * fastSlotAt g z .shift trivial‖ *
          ‖Complex.exp (-((smallOmega S : ℝ) : ℂ) * fastClockShift v 1)‖
        ≤ ((1 + ρ) * (7 / 4 * κ.slot)) * Real.exp (B * ρ) :=
          mul_le_mul hsum hshift (norm_nonneg _) (by positivity)
      _ = ((1 + ρ) * Real.exp (B * ρ)) * (7 / 4 * κ.slot) := by ring
      _ < (8 / 7 : ℝ) * (7 / 4 * κ.slot) := mul_lt_mul_of_pos_right hfactor hA
      _ = 2 * κ.slot := by ring
  have htheta (c : Fin 2) :
      ‖z t + fastClockShift v c * fastSlotAt g z (.leadInverse c) (by trivial)‖ < 2 * κ.slot := by
    calc ‖z t + fastClockShift v c * fastSlotAt g z (.leadInverse c) (by trivial)‖
        ≤ (1 + ρ) * (7 / 4 * κ.slot) := by
          calc _ ≤ ‖z t‖ + ‖fastClockShift v c *
                fastSlotAt g z (.leadInverse c) (by trivial)‖ := norm_add_le _ _
            _ ≤ 7 / 4 * κ.slot + ρ * (7 / 4 * κ.slot) := by
              gcongr
              · exact hz t
              · rw [norm_mul]
                exact mul_le_mul (hv c) (hlead c) (norm_nonneg _) hρ
            _ = (1 + ρ) * (7 / 4 * κ.slot) := by ring
      _ ≤ (1 + ρ) * Real.exp (B * ρ) * (7 / 4 * κ.slot) := by
          have hExp : 1 ≤ Real.exp (B * ρ) := Real.one_le_exp_iff.mpr (mul_nonneg hB0 hρ)
          have hfactor' : 1 + ρ ≤ (1 + ρ) * Real.exp (B * ρ) := by
            calc 1 + ρ = (1 + ρ) * 1 := by ring
              _ ≤ (1 + ρ) * Real.exp (B * ρ) :=
                  mul_le_mul_of_nonneg_left hExp (by positivity)
          calc (1 + ρ) * (7 / 4 * κ.slot) ≤
                ((1 + ρ) * Real.exp (B * ρ)) * (7 / 4 * κ.slot) :=
                  mul_le_mul_of_nonneg_right hfactor' (by positivity)
            _ = (1 + ρ) * Real.exp (B * ρ) * (7 / 4 * κ.slot) := by ring
      _ < 2 * κ.slot := by
          calc _ < (8 / 7 : ℝ) * (7 / 4 * κ.slot) :=
                mul_lt_mul_of_pos_right hfactor (by positivity)
            _ = 2 * κ.slot := by ring
  have hsimple : ‖z t‖ * Real.exp (B * ρ) < 2 * κ.slot := by
    calc ‖z t‖ * Real.exp (B * ρ)
        ≤ (7 / 4 * κ.slot) * Real.exp (B * ρ) :=
          mul_le_mul_of_nonneg_right (hz t) (by positivity)
      _ ≤ (1 + ρ) * Real.exp (B * ρ) * (7 / 4 * κ.slot) := by
          have h1 : (1 : ℝ) ≤ 1 + ρ := by linarith
          calc (7 / 4 * κ.slot) * Real.exp (B * ρ)
              = 1 * ((7 / 4 * κ.slot) * Real.exp (B * ρ)) := by ring
            _ ≤ (1 + ρ) * ((7 / 4 * κ.slot) * Real.exp (B * ρ)) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (1 + ρ) * Real.exp (B * ρ) * (7 / 4 * κ.slot) := by ring
      _ < 2 * κ.slot := by
          calc _ < (8 / 7 : ℝ) * (7 / 4 * κ.slot) :=
                mul_lt_mul_of_pos_right hfactor (by positivity)
            _ = 2 * κ.slot := by ring
  cases hs : ((fastSlotEquiv g).symm t).1 with
  | charge =>
      simp only [smallSlotShift, hs, otherMixedClock]
      calc ‖z t * Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v 0 +
            ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v 1)‖
          = ‖z t‖ * ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v 0 +
              ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v 1)‖ :=
            norm_mul _ _
        _ ≤ ‖z t‖ * Real.exp (B * ρ) := mul_le_mul_of_nonneg_left hcharge (norm_nonneg _)
        _ < 2 * κ.slot := hsimple
  | shift =>
      simp only [smallSlotShift, fastSlotShift, hs, otherMixedClock]
      calc ‖z t * Complex.exp (-((smallOmega S : ℝ) : ℂ) * fastClockShift v 1)‖
          = ‖z t‖ * ‖Complex.exp (-((smallOmega S : ℝ) : ℂ) * fastClockShift v 1)‖ := norm_mul _ _
        _ ≤ ‖z t‖ * Real.exp (B * ρ) := mul_le_mul_of_nonneg_left hshift (norm_nonneg _)
        _ < 2 * κ.slot := hsimple
  | shiftNode l =>
      simp only [smallSlotShift, fastSlotShift, hs, otherMixedClock]
      calc ‖z t * Complex.exp (-((smallOmega S : ℝ) : ℂ) * fastClockShift v 1)‖
          = ‖z t‖ * ‖Complex.exp (-((smallOmega S : ℝ) : ℂ) * fastClockShift v 1)‖ := norm_mul _ _
        _ ≤ ‖z t‖ * Real.exp (B * ρ) := mul_le_mul_of_nonneg_left hshift (norm_nonneg _)
        _ < 2 * κ.slot := hsimple
  | shiftOrdinary =>
      simp only [smallSlotShift, fastSlotShift, hs, otherMixedClock]
      exact hordinary
  | inverse =>
      simp only [smallSlotShift, fastSlotShift, hs]
      exact lt_of_le_of_lt (hz t) (by nlinarith [κ.slot_pos])
  | thetaNode c l =>
      simp only [smallSlotShift, fastSlotShift, hs]
      exact lt_of_le_of_lt (hz t) (by nlinarith [κ.slot_pos])
  | thetaOrdinary c =>
      simp only [smallSlotShift, fastSlotShift, hs]
      exact htheta c
  | leadInverse c =>
      simp only [smallSlotShift, fastSlotShift, hs]
      exact lt_of_le_of_lt (hz t) (by nlinarith [κ.slot_pos])

private theorem smallPrefix_inverseSlot_fixed {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (v : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    smallSlotShift g ν v z (fastPoleRatio g (fastExtension D)).inverseSlot =
      z (fastPoleRatio g (fastExtension D)).inverseSlot := by
  let inv : FastSlotIndex g := ⟨.inverse, by trivial⟩
  have hinv : (fastPoleRatio g (fastExtension D)).inverseSlot = fastSlotEquiv g inv := rfl
  rw [hinv]
  simp [smallSlotShift, fastSlotShift, Equiv.symm_apply_apply]

set_option maxHeartbeats 10000000 in
/-- The bin truncation stays inside the geometric cutoff once the inverse slot is `O(2^{-p})`.
Source: `08-mixed.tex:1166–1183`. -/
private theorem smallPrefix_degree_ratio_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) (p : ℤ) (inv u : ℝ)
    (hinv0 : 0 ≤ inv) (hinv : inv ≤ (2 : ℝ) ^ (3 - p))
    (hunit : g.leadingCoeff 0 / g.leadingCoeff 1 * Real.exp (-3 * κ.backgroundBound) ≤ u) :
    (fastGevreyDegree κ.gevrey p : ℝ) * inv * (5 / 3) ≤
      u * geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio := by
  set Cut := geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio
  set R := g.leadingCoeff 0 / g.leadingCoeff 1
  have hpow2 : 0 ≤ (2 : ℝ) ^ p := zpow_nonneg (by norm_num) _
  have hpow3 : 0 ≤ (2 : ℝ) ^ (3 - p) := zpow_nonneg (by norm_num) _
  have hdeg : (fastGevreyDegree κ.gevrey p : ℝ) ≤ κ.gevrey * (2 : ℝ) ^ p :=
    Nat.floor_le (mul_nonneg κ.gevrey_pos.le hpow2)
  have hstep : (fastGevreyDegree κ.gevrey p : ℝ) * inv ≤
      (κ.gevrey * (2 : ℝ) ^ p) * (2 : ℝ) ^ (3 - p) :=
    mul_le_mul hdeg hinv hinv0 (mul_nonneg κ.gevrey_pos.le hpow2)
  have hfive : (fastGevreyDegree κ.gevrey p : ℝ) * inv * (5 / 3) ≤
      (κ.gevrey * (2 : ℝ) ^ p) * (2 : ℝ) ^ (3 - p) * (5 / 3) :=
    mul_le_mul_of_nonneg_right hstep (by norm_num)
  have hadd : (2 : ℝ) ^ p * (2 : ℝ) ^ (3 - p) = 8 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hrew : (κ.gevrey * (2 : ℝ) ^ p) * (2 : ℝ) ^ (3 - p) * (5 / 3) =
      (40 / 3) * κ.gevrey := by
    calc (κ.gevrey * (2 : ℝ) ^ p) * (2 : ℝ) ^ (3 - p) * (5 / 3)
        = κ.gevrey * ((2 : ℝ) ^ p * (2 : ℝ) ^ (3 - p)) * (5 / 3) := by ring
      _ = κ.gevrey * 8 * (5 / 3) := by rw [hadd]
      _ = (40 / 3) * κ.gevrey := by ring
  have hident : κ.gevrey =
      κ.gevrey * Real.exp (3 * κ.backgroundBound) * Real.exp (-3 * κ.backgroundBound) := by
    rw [mul_assoc, ← Real.exp_add]
    simp [Real.exp_zero]
  have hgev : κ.gevrey * Real.exp (3 * κ.backgroundBound) ≤ R * Cut / 64 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 64)]
    linarith [κ.gevrey_small]
  have hcut0 : 0 ≤ Cut := by
    dsimp [Cut, geometricGevreyCutoff]
    exact le_min zero_le_one (by
      have hlog : Real.log G.ratio < 0 := Real.log_neg G.ratio_positive G.ratio_small
      have hrho : 0 ≤ mixedSmallRatioRadius S := by
        have hden : 0 < mixedRateDenominator S := by
          unfold mixedRateDenominator
          exact Nat.mul_pos
            (Finset.prod_pos fun j _ =>
              Nat.mul_pos (S.left.intercept j).den_pos (S.left.slope j).den_pos)
            (Finset.prod_pos fun j _ =>
              Nat.mul_pos (S.right.intercept j).den_pos (S.right.slope j).den_pos)
        have hmass : 0 ≤ 1 + mixedMassSlopeConstant S := by
          unfold mixedMassSlopeConstant
          positivity
        unfold mixedSmallRatioRadius
        exact div_nonneg (le_min zero_le_one
          (div_nonneg zero_le_one (le_of_lt (Nat.cast_pos.mpr hden))))
          (mul_nonneg (by norm_num) hmass)
      have hpos : 0 ≤ -Real.log G.ratio * mixedSmallRatioRadius S / 16 := by
        have hneglog : 0 ≤ -Real.log G.ratio := neg_nonneg.mpr hlog.le
        positivity
      exact hpos)
  have hmain : (40 / 3) * κ.gevrey ≤ (5 / 24) * (R * Real.exp (-3 * κ.backgroundBound)) * Cut := by
    have hleft : (40 / 3) * κ.gevrey =
        (40 / 3) * (κ.gevrey * Real.exp (3 * κ.backgroundBound) *
          Real.exp (-3 * κ.backgroundBound)) := by
      conv_lhs => rw [hident]
    have hmid : (40 / 3) * (κ.gevrey * Real.exp (3 * κ.backgroundBound) *
          Real.exp (-3 * κ.backgroundBound)) ≤
        (40 / 3) * ((R * Cut / 64) * Real.exp (-3 * κ.backgroundBound)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact mul_le_mul_of_nonneg_right hgev (Real.exp_nonneg _)
    have hright : (40 / 3) * ((R * Cut / 64) * Real.exp (-3 * κ.backgroundBound)) =
        (5 / 24) * (R * Real.exp (-3 * κ.backgroundBound)) * Cut := by ring
    calc (40 / 3) * κ.gevrey = (40 / 3) * (κ.gevrey * Real.exp (3 * κ.backgroundBound) *
          Real.exp (-3 * κ.backgroundBound)) := hleft
      _ ≤ (40 / 3) * ((R * Cut / 64) * Real.exp (-3 * κ.backgroundBound)) := hmid
      _ = (5 / 24) * (R * Real.exp (-3 * κ.backgroundBound)) * Cut := hright
  have hsmall : (5 / 24) * (R * Real.exp (-3 * κ.backgroundBound)) * Cut ≤
      (R * Real.exp (-3 * κ.backgroundBound)) * Cut := by
    have hcoef : (5 / 24 : ℝ) ≤ 1 := by norm_num
    have hbase : 0 ≤ R * Real.exp (-3 * κ.backgroundBound) * Cut := by
      have hR : 0 ≤ R := div_nonneg (g.leading_pos 0).le (g.leading_pos 1).le
      exact mul_nonneg (mul_nonneg hR (Real.exp_nonneg _)) hcut0
    calc (5 / 24) * (R * Real.exp (-3 * κ.backgroundBound)) * Cut
        = (5 / 24) * (R * Real.exp (-3 * κ.backgroundBound) * Cut) := by ring
      _ ≤ 1 * (R * Real.exp (-3 * κ.backgroundBound) * Cut) :=
          mul_le_mul_of_nonneg_right hcoef hbase
      _ = (R * Real.exp (-3 * κ.backgroundBound)) * Cut := by ring
  calc (fastGevreyDegree κ.gevrey p : ℝ) * inv * (5 / 3)
      ≤ (40 / 3) * κ.gevrey := by rw [← hrew]; exact hfive
    _ ≤ (5 / 24) * (R * Real.exp (-3 * κ.backgroundBound)) * Cut := hmain
    _ ≤ (R * Real.exp (-3 * κ.backgroundBound)) * Cut := hsmall
    _ ≤ u * Cut := by
        have hfloor : R * Real.exp (-3 * κ.backgroundBound) ≤ u := by simpa [R] using hunit
        exact mul_le_mul_of_nonneg_right hfloor hcut0

set_option maxHeartbeats 10000000 in
/-- After the ratio transition the word jet is bounded independently of the bin on the `7/4` slot polydisc.
Source: `08-mixed.tex:1130–1135,1166–1183`. -/
theorem smallValue_true_uniform_bound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ (p : ℤ)
      (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n),
      y.2 ∈ (fastChartData A).ordinaryDomain →
      fastCoefficientPoint (fastChartData A) y.2 ∈ smallCoefficientRoom G →
      (∀ t, ‖y.1 t‖ ≤ 7 / 4 * κ.slot) →
      2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ →
      (fastGevreyDegree κ.gevrey p : ℝ) *
          ‖y.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖ * (5 / 3) ≤
        ‖g.ratioUnit (fastExtension D) y.2‖ *
          geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio →
      ‖smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p y‖ ≤ M₀ := by
  let Y := fastChartData A
  let Bcoef : ℝ := |fastChargeWeight ν| +
    |(mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)| + |(smallOmega S : ℝ)|
  let β := mixedContourBase (mixedRoomData S)
  let rA := 2 * G.amplitude / (64 * β)
  let rI := 2 * G.inputRadius / (64 * β)
  let rP := 2 * G.parameterRadius / (64 * β)
  let ρs : ℝ := min (1 / 64) (Real.log (9 / 8) / (Bcoef + 1))
  let ρ : ℝ := min ρs (min (rA / 8) (min (rI / 8) (rP / 8)))
  have hβ : 0 < β := lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
  have hrA : 0 < rA := by
    dsimp [rA]
    exact div_pos (mul_pos (by norm_num) G.amplitude_positive) (mul_pos (by norm_num) hβ)
  have hrI : 0 < rI := by
    dsimp [rI]
    exact div_pos (mul_pos (by norm_num) G.input_positive) (mul_pos (by norm_num) hβ)
  have hrP : 0 < rP := by
    dsimp [rP]
    exact div_pos (mul_pos (by norm_num) G.parameter_positive) (mul_pos (by norm_num) hβ)
  have hlog : 0 < Real.log (9 / 8) := Real.log_pos (by norm_num)
  have hBcoef : 0 ≤ Bcoef := by
    dsimp [Bcoef]
    positivity
  have hρs : 0 < ρs := lt_min (by norm_num) (div_pos hlog (by positivity))
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact lt_min hρs (lt_min (div_pos hrA (by norm_num))
      (lt_min (div_pos hrI (by norm_num)) (div_pos hrP (by norm_num))))
  have hρs' : ρ ≤ ρs := min_le_left _ _
  have hρsmall : ρ ≤ 1 / 64 := hρs'.trans (min_le_left _ _)
  have hρlog : ρ ≤ Real.log (9 / 8) / (Bcoef + 1) := hρs'.trans (min_le_right _ _)
  have hρA : ρ ≤ rA / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hρI : ρ ≤ rI / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρP : ρ ≤ rP / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hBρ : Bcoef * ρ ≤ Real.log (9 / 8) := by
    have h' : ρ * (Bcoef + 1) ≤ Real.log (9 / 8) := (le_div_iff₀ (by positivity)).mp hρlog
    calc Bcoef * ρ ≤ (Bcoef + 1) * ρ := by nlinarith
      _ = ρ * (Bcoef + 1) := by ring
      _ ≤ Real.log (9 / 8) := h'
  have hExp : Real.exp (Bcoef * ρ) ≤ 9 / 8 := by
    calc Real.exp (Bcoef * ρ) ≤ Real.exp (Real.log (9 / 8)) := Real.exp_le_exp.mpr hBρ
      _ = 9 / 8 := Real.exp_log (by norm_num)
  have hfactor : (1 + ρ) * Real.exp (Bcoef * ρ) < 8 / 7 := by
    calc (1 + ρ) * Real.exp (Bcoef * ρ) ≤ (1 + (1 / 64 : ℝ)) * (9 / 8) := by gcongr
      _ < 8 / 7 := by norm_num
  let Mbase := smallPrefix_baseBound g G I κ ν
  have hMbase : 0 ≤ Mbase := smallPrefix_baseBound_nonneg g G I κ ν
  refine ⟨smallPrefix_jetBoundConstant C word ρ Mbase,
    smallPrefix_jetBoundConstant_nonneg word ρ Mbase hρ hMbase, ?_⟩
  intro p y hOrd hpt hSlots hFloor hGeom
  let Q := fastPoleRatio g (fastExtension D)
  let pt := fastCoefficientPoint Y y.2
  let f : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ := fun v =>
    smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν true p
      (smallSlotShift g ν v.1 y.1, y.2) (pt + v.2)
  have hunit_ne : g.ratioUnit (fastExtension D) y.2 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hFloor
    nlinarith [κ.cutoff_pos]
  have hShift : ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ρ,
      ((smallSlotShift g ν v.1 y.1, y.2), pt + v.2) ∈
        smallJointWideRoom G g Y κ.cutoff κ.slot ν true p ∧
      ‖f v‖ ≤ Mbase := by
    intro v hv
    have hvn : ‖v‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have hvle : ‖v‖ ≤ ρ := hvn.le
    have hvclock : ∀ c, ‖fastClockShift v.1 c‖ ≤ ρ := by
      intro c
      fin_cases c
      · have h1 : ‖(v.1).1‖ ≤ ‖v.1‖ := norm_fst_le v.1
        have h2 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
        simpa [fastClockShift] using h1.trans (h2.trans hvle)
      · have h1 : ‖(v.1).2‖ ≤ ‖v.1‖ := norm_snd_le v.1
        have h2 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
        simpa [fastClockShift] using h1.trans (h2.trans hvle)
    have hslots' : ∀ t, ‖smallSlotShift g ν v.1 y.1 t‖ < 2 * κ.slot :=
      smallPrefix_slotShift_norm_lt_two g κ ν ρ Bcoef hρ.le
        (by dsimp [Bcoef]; nlinarith [abs_nonneg (fastChargeWeight ν),
          abs_nonneg ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)),
          abs_nonneg (smallOmega S : ℝ)])
        (by dsimp [Bcoef]; nlinarith [abs_nonneg (fastChargeWeight ν),
          abs_nonneg ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ))])
        hfactor y.1 hSlots v.1 hvclock
    have hslotsle : ∀ t, ‖smallSlotShift g ν v.1 y.1 t‖ ≤ 2 * κ.slot :=
      fun t => (hslots' t).le
    have hvcoeff : ‖v.2‖ ≤ ρ := (norm_snd_le v).trans hvle
    have hpt' : pt + v.2 ∈ mixedSmallCoefficientRoom G (64 * β) :=
      smallPrefix_coefficientCompactSet_sub_room G
        (smallPrefix_coefficient_shift_mem pt v.2 ρ (by simpa [smallCoefficientRoom, pt] using hpt)
          hvcoeff (by simpa [rA, β] using hρA) (by simpa [rI, β] using hρI)
          (by simpa [rP, β] using hρP))
    have hθ0 := smallPrefix_correction_ne_zero g κ (smallSlotShift g ν v.1 y.1) hslotsle 0
    have hθ1 := smallPrefix_correction_ne_zero g κ (smallSlotShift g ν v.1 y.1) hslotsle 1
    have hnum : (∑ t, Q.numerator t y.2 * smallSlotShift g ν v.1 y.1 t) =
        smallTheta g 0 (smallSlotShift g ν v.1 y.1) := by
      simp [Q, fastPoleRatio, smallTheta]
    have hden : (∑ t, Q.denominator t y.2 * smallSlotShift g ν v.1 y.1 t) =
        smallTheta g 1 (smallSlotShift g ν v.1 y.1) := by
      simp [Q, fastPoleRatio, smallTheta, otherMixedClock]
    have hjoint : ((smallSlotShift g ν v.1 y.1, y.2), pt + v.2) ∈
        smallJointWideRoom G g Y κ.cutoff κ.slot ν true p := by
      refine ⟨hOrd, hpt', hslots', ?_, ?_, (fun h => by cases h), hFloor⟩
      · rw [hnum]
        exact mul_ne_zero hunit_ne hθ0
      · rw [hden]
        exact hθ1
    have hinvFixed := smallPrefix_inverseSlot_fixed g ν v.1 y.1
    have hratio : ‖smallInverseRatio g (fastExtension D)
        (smallSlotShift g ν v.1 y.1, y.2)‖ ≤
        ‖y.1 Q.inverseSlot‖ * (5 / 3) / ‖g.ratioUnit (fastExtension D) y.2‖ := by
      have hle := smallPrefix_inverseRatio_le g κ (smallSlotShift g ν v.1 y.1) y.2 hslotsle
      simpa [hinvFixed, Q] using hle
    have hu : 0 < ‖g.ratioUnit (fastExtension D) y.2‖ :=
      lt_trans (mul_pos (by norm_num) κ.cutoff_pos) hFloor
    have hJ : (fastGevreyDegree κ.gevrey p : ℝ) *
        ‖smallInverseRatio g (fastExtension D) (smallSlotShift g ν v.1 y.1, y.2)‖ ≤
        geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio := by
      have hdeg0 : 0 ≤ (fastGevreyDegree κ.gevrey p : ℝ) := Nat.cast_nonneg _
      calc (fastGevreyDegree κ.gevrey p : ℝ) *
            ‖smallInverseRatio g (fastExtension D) (smallSlotShift g ν v.1 y.1, y.2)‖
          ≤ (fastGevreyDegree κ.gevrey p : ℝ) *
              (‖y.1 Q.inverseSlot‖ * (5 / 3) / ‖g.ratioUnit (fastExtension D) y.2‖) :=
            mul_le_mul_of_nonneg_left hratio hdeg0
        _ = ((fastGevreyDegree κ.gevrey p : ℝ) * ‖y.1 Q.inverseSlot‖ * (5 / 3)) /
              ‖g.ratioUnit (fastExtension D) y.2‖ := by ring
        _ ≤ (‖g.ratioUnit (fastExtension D) y.2‖ *
              geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio) /
              ‖g.ratioUnit (fastExtension D) y.2‖ := by
            gcongr
        _ = geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio := by field_simp
    have hbase := smallPrefix_baseValue_le g G I κ ν hν p
      (smallSlotShift g ν v.1 y.1, y.2) (pt + v.2) hslotsle hpt' hJ
    refine ⟨hjoint, ?_⟩
    simpa [f] using hbase
  have hAnalytic : AnalyticOnNhd ℂ f (Metric.ball 0 ρ) := by
    intro v hv
    have hroom := (hShift v hv).1
    let shift : ((ℂ × ℂ) × MixedCoefficientPoint S) →
        ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          MixedCoefficientPoint S :=
      fun v' => ((smallSlotShift g ν v'.1 y.1, y.2), pt + v'.2)
    have hbaseAt := (smallBaseValueAt_analyticOnNhd_joint G g I κ Y ν true p) (shift v) hroom
    have hmap : AnalyticAt ℂ (fun v' : (ℂ × ℂ) × MixedCoefficientPoint S => (y, v')) v :=
      analyticAt_const.prod analyticAt_id
    have hshiftAt : AnalyticAt ℂ shift v :=
      (smallValue_shiftPoint_analyticAt g Y ν (q := (y, v)) hOrd).comp hmap
    have hcomp := AnalyticAt.comp (f := shift)
      (g := fun q => smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν true p q.1 q.2)
      hbaseAt hshiftAt
    simpa [f, shift, Function.comp_def, pt] using hcomp
  have hBound : ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ρ, ‖f v‖ ≤ Mbase :=
    fun v hv => (hShift v hv).2
  have hzero : (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ∈
      Metric.ball 0 (ρ / (3 : ℝ) ^ word.length) := by
    rw [Metric.mem_ball, dist_zero_right, norm_zero]
    exact div_pos hρ (pow_pos (by norm_num : (0 : ℝ) < 3) _)
  have hjet : ‖mixedOutputJet C f word 0‖ ≤ smallPrefix_jetBoundConstant C word ρ Mbase :=
    smallPrefix_jet_bound (C := C) word f ρ Mbase hρ hAnalytic hBound 0 hzero
  have hvalue : smallValue g Y word κ.cutoff κ.gevrey ν true p y =
      mixedOutputJet C f word 0 := rfl
  rw [hvalue]
  exact hjet

set_option maxHeartbeats 10000000 in
/-- With the inverse argument frozen, the Taylor coefficients in the other slots are uniform in the bin.
Source: `08-mixed.tex:664–675,1166–1183`. -/
private theorem smallValue_true_smallTaylorCoeff_uniform {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν)
    (β : Fin (Fintype.card (FastSlotIndex g)) → ℕ)
    (hβ : β (fastPoleRatio g (fastExtension D)).inverseSlot = 0) :
    ∃ M : ℝ, ∀ (p : ℤ) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n),
      y.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) →
      fastCoefficientPoint (fastChartData A) y.2 ∈ smallCoefficientRoom G →
      (∀ t, ‖y.1 t‖ ≤ 3 / 2 * κ.slot) →
      (fastGevreyDegree κ.gevrey p : ℝ) *
          ‖y.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖ * (5 / 3) ≤
        ‖g.ratioUnit (fastExtension D) y.2‖ *
          geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio →
      ‖smallTaylorCoeff (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p) y β‖ ≤
        M := by
  obtain ⟨M₀, -, hUV⟩ := smallValue_true_uniform_bound g G I κ word ν hν
  refine ⟨M₀ * (κ.slot / 4)⁻¹ ^ (∑ t, β t), ?_⟩
  intro p y hyb hcoeff hsl hgev
  set Q := fastPoleRatio g (fastExtension D)
  have hρ : 0 < κ.slot / 4 := div_pos κ.slot_pos (by norm_num)
  refine smallTaylorCoeff_norm_le_frozen
    (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
    (smallValue_analytic_wide G g I κ word ν true p) hρ Q.inverseSlot ?_ β hβ
  intro y' hy2 hyinv hyd
  have hord : y'.2 ∈ (fastChartData A).ordinaryDomain := by
    rw [hy2]
    exact κ.ball_inside (Metric.closedBall_subset_ball (by nlinarith [κ.radius_pos]) hyb)
  have hsl' : ∀ t, ‖y'.1 t‖ ≤ 7 / 4 * κ.slot := fun t => by
    have := norm_sub_norm_le (y'.1 t) (y.1 t)
    linarith [hyd t, hsl t]
  have hfloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y'.2‖ := by
    rw [hy2]
    exact smallPrefix_unit_room g κ y.2
      (Metric.closedBall_subset_closedBall (by nlinarith [κ.radius_pos]) hyb)
  have hgev' : (fastGevreyDegree κ.gevrey p : ℝ) *
      ‖y'.1 Q.inverseSlot‖ * (5 / 3) ≤
      ‖g.ratioUnit (fastExtension D) y'.2‖ *
        geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio := by
    rw [hyinv, hy2]
    exact hgev
  have hθ0 := smallPrefix_theta_le g κ y'.1 (fun t => (hsl' t).trans (by nlinarith [κ.slot_pos])) 0
  have hθ1 := smallPrefix_theta_le g κ y'.1 (fun t => (hsl' t).trans (by nlinarith [κ.slot_pos])) 1
  have hnum : (∑ t, Q.numerator t y'.2 * y'.1 t) = smallTheta g 0 y'.1 := by
    simp [Q, fastPoleRatio, smallTheta]
  have hden : (∑ t, Q.denominator t y'.2 * y'.1 t) = smallTheta g 1 y'.1 := by
    simp [Q, fastPoleRatio, smallTheta, otherMixedClock]
  have hunit_ne : g.ratioUnit (fastExtension D) y'.2 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hfloor
    nlinarith [κ.cutoff_pos]
  have hne0 := smallPrefix_correction_ne_zero g κ y'.1
    (fun t => (hsl' t).trans (by nlinarith [κ.slot_pos])) 0
  have hne1 := smallPrefix_correction_ne_zero g κ y'.1
    (fun t => (hsl' t).trans (by nlinarith [κ.slot_pos])) 1
  refine ⟨⟨hord, smallPrefix_coeff128_sub_64 G (by rw [hy2]; exact hcoeff),
      fun t => lt_of_le_of_lt (hsl' t) (by nlinarith [κ.slot_pos]), ?_, ?_,
      (fun h => by cases h), hfloor⟩, ?_⟩
  · rw [hnum]
    exact mul_ne_zero hunit_ne hne0
  · rw [hden]
    exact hne1
  · exact hUV p y' hord (by rw [hy2]; exact hcoeff) hsl' hfloor hgev'

set_option maxHeartbeats 10000000 in
/-- After the ratio transition the regular bin extractions have margin-free ball bounds. Source: `08-mixed.tex:1152–1183`. -/
theorem smallPreChart_prefix_ball {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) :
    ∀ (j : Fin m) (α : Space j.val),
      g.ratioNode.val < j.val →
        j.val < g.retirementNode.val + 1 →
          ∀ (hν : 0 ≤ weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) α),
            ∃ (C₀ : ℝ) (ε₀ : ℝ) (M : ℝ) (c : ℝ),
              1 ≤ C₀ ∧
                0 < ε₀ ∧
                  0 ≤ M ∧
                    0 ≤ c ∧
                      ∀ (p : ℤ) (W s : ℝ),
                        1 ≤ W →
                          0 ≤ s →
                            ∀
                              x₀ ∈
                                (((smallBasePres g (fastChartData A)
                                              (weightedCharge (g.leadingNode 0)
                                                (g.leadingCoeff 0) α)
                                              hν).withRoomValue
                                          (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot
                                            (weightedCharge (g.leadingNode 0)
                                              (g.leadingCoeff 0) α)
                                            (bandStage g.ratioNode j.val) p)
                                          (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot
                                            (weightedCharge (g.leadingNode 0)
                                              (g.leadingCoeff 0) α)
                                            (bandStage g.ratioNode j.val) p)
                                          (smallValue g (fastChartData A) word κ.cutoff κ.gevrey
                                            (weightedCharge (g.leadingNode 0)
                                              (g.leadingCoeff 0) α)
                                            (bandStage g.ratioNode j.val) p)
                                          (AnalyticOnNhd.mono
                                            (smallValue_analytic_wide G g I κ word
                                              (weightedCharge (g.leadingNode 0)
                                                (g.leadingCoeff 0) α)
                                              (bandStage g.ratioNode j.val) p)
                                            (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot
                                              (weightedCharge (g.leadingNode 0)
                                                (g.leadingCoeff 0) α)
                                              (bandStage g.ratioNode j.val) p))).restrictBall
                                      κ.radius κ.radius_pos).extractDomain
                                  j.val,
                              binModulus (fastExtension D) g.ratioNode x₀ ∈ binRange p →
                                (∀ (l : Fin m), j ≤ l → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
                                  (∀ (l : Fin m), j ≤ l → |(flagScales (fastExtension D) x₀ l).re| ≤ s) →
                                    AnalyticOnNhd ℂ
                                        (((smallBasePres g (fastChartData A)
                                                  (weightedCharge (g.leadingNode 0)
                                                    (g.leadingCoeff 0) α)
                                                  hν).withRoomValue
                                              (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot
                                                (weightedCharge (g.leadingNode 0)
                                                  (g.leadingCoeff 0) α)
                                                (bandStage g.ratioNode j.val) p)
                                              (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot
                                                (weightedCharge (g.leadingNode 0)
                                                  (g.leadingCoeff 0) α)
                                                (bandStage g.ratioNode j.val) p)
                                              (smallValue g (fastChartData A) word κ.cutoff κ.gevrey
                                                (weightedCharge (g.leadingNode 0)
                                                  (g.leadingCoeff 0) α)
                                                (bandStage g.ratioNode j.val) p)
                                              (AnalyticOnNhd.mono
                                                (smallValue_analytic_wide G g I κ word
                                                  (weightedCharge (g.leadingNode 0)
                                                    (g.leadingCoeff 0) α)
                                                  (bandStage g.ratioNode j.val) p)
                                                (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot
                                                  (weightedCharge (g.leadingNode 0)
                                                    (g.leadingCoeff 0) α)
                                                  (bandStage g.ratioNode j.val) p))).extract
                                          j.val (LT.lt.le j.isLt) α)
                                        (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ∧
                                      ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
                                        ‖((smallBasePres g (fastChartData A)
                                                      (weightedCharge (g.leadingNode 0)
                                                        (g.leadingCoeff 0) α)
                                                      hν).withRoomValue
                                                  (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot
                                                    (weightedCharge (g.leadingNode 0)
                                                      (g.leadingCoeff 0) α)
                                                    (bandStage g.ratioNode j.val) p)
                                                  (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot
                                                    (weightedCharge (g.leadingNode 0)
                                                      (g.leadingCoeff 0) α)
                                                    (bandStage g.ratioNode j.val) p)
                                                  (smallValue g (fastChartData A) word κ.cutoff κ.gevrey
                                                    (weightedCharge (g.leadingNode 0)
                                                      (g.leadingCoeff 0) α)
                                                    (bandStage g.ratioNode j.val) p)
                                                  (AnalyticOnNhd.mono
                                                    (smallValue_analytic_wide G g I κ word
                                                      (weightedCharge (g.leadingNode 0)
                                                        (g.leadingCoeff 0) α)
                                                      (bandStage g.ratioNode j.val) p)
                                                    (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot
                                                      (weightedCharge (g.leadingNode 0)
                                                        (g.leadingCoeff 0) α)
                                                      (bandStage g.ratioNode j.val) p))).extract
                                              j.val (LT.lt.le j.isLt) α x‖ ≤
                                          M * Real.exp (c * s) := by
  classical
  intro j α hratio hret hν
  have hstage : bandStage g.ratioNode j.val = true := decide_eq_true hratio
  simp only [hstage]
  set ν := weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) α
  set Y := fastChartData A
  set B := smallBasePres g Y ν hν
  set Q := fastPoleRatio g (fastExtension D)
  obtain ⟨C₁, K₁, κ₁, c₁, hC₁, -, hκ₁, hc₁, hmot⟩ := smallPoint_motion g κ ν hν
  obtain ⟨C₃, κ₃, c₃, hC₃, hκ₃, hc₃, hrel⟩ :=
    smallInverseArgument_relative_motion g κ ν hν
  have hjret : j.val ≤ g.retirementNode.val := by omega
  have hT : ∀ β : Fin B.count → ℕ, ∃ Mβ : ℝ, β Q.inverseSlot = 0 → ∀ (p : ℤ)
      (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n),
      y.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) →
      fastCoefficientPoint Y y.2 ∈ smallCoefficientRoom G →
      (∀ t, ‖y.1 t‖ ≤ 3 / 2 * κ.slot) →
      (fastGevreyDegree κ.gevrey p : ℝ) * ‖y.1 Q.inverseSlot‖ * (5 / 3) ≤
        ‖g.ratioUnit (fastExtension D) y.2‖ *
          geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio →
      ‖smallTaylorCoeff (smallValue g Y word κ.cutoff κ.gevrey ν true p) y β‖ ≤ Mβ := by
    intro β
    by_cases hβ : β Q.inverseSlot = 0
    · obtain ⟨Mβ, h⟩ := smallValue_true_smallTaylorCoeff_uniform g G I κ word ν hν β hβ
      exact ⟨Mβ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hβ⟩
  choose Mb hMb using hT
  have hlate : ¬ B.Early j.val Q.inverseSlot := by
    have h : flagFirstIndex (B.exponent Q.inverseSlot) = g.retirementNode.val + 1 - 1 :=
      smallPreChart_pole_inverse_first g ν hν
    unfold FlagPresentation.Early
    omega
  obtain ⟨M, c₂, hM, hc₂, hball⟩ :=
    B.extract_ball_of_scaled_bounds j.val (LT.lt.le j.isLt) α K₁ Mb
  set C₀ := max C₁ C₃
  have hC₀ : 1 ≤ C₀ := le_trans hC₁ (le_max_left _ _)
  set c := c₁ + c₂ + c₃
  have hc0 : 0 ≤ c := by positivity
  set ε₀ := min (1 / (κ₃ + 1)) (min 1 (κ.slot / (4 * κ₁))) with hε₀
  have hε₀0 : 0 < ε₀ := by
    rw [hε₀]
    refine lt_min (div_pos one_pos (by linarith [hκ₃]))
      (lt_min one_pos (div_pos κ.slot_pos (mul_pos (by norm_num) hκ₁)))
  have hε₀k : ε₀ * κ₃ ≤ 1 := by
    have h : ε₀ ≤ 1 / (κ₃ + 1) := by rw [hε₀]; exact min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hε₀' : ε₀ ≤ min 1 (κ.slot / (4 * κ₁)) := by rw [hε₀]; exact min_le_right _ _
  have hε₀1 : ε₀ ≤ 1 := hε₀'.trans (min_le_left _ _)
  have hε₀r : ε₀ * κ₁ ≤ κ.slot / 4 := by
    have h : ε₀ ≤ κ.slot / (4 * κ₁) := hε₀'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  refine ⟨C₀, ε₀, M, c, hC₀, hε₀0, hM, hc0, ?_⟩
  intro p W s hW hs x₀ hx₀ hbin hWx hsx
  set ε := ε₀ * Real.exp (-(c * s)) with hε
  have hεpos : 0 < ε := by positivity
  have hexp1 : Real.exp (-(c * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hεε₀ : ε ≤ ε₀ := by
    calc
      ε = ε₀ * Real.exp (-(c * s)) := rfl
      _ ≤ ε₀ * 1 := mul_le_mul_of_nonneg_left hexp1 hε₀0.le
      _ = ε₀ := mul_one _
  have hε1 : ε ≤ 1 := hεε₀.trans hε₀1
  have hεκ₃ : ε * κ₃ * Real.exp (c₃ * s) ≤ 1 := by
    have h1 : Real.exp (-(c * s)) * Real.exp (c₃ * s) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    calc
      ε * κ₃ * Real.exp (c₃ * s) =
          ε₀ * κ₃ * (Real.exp (-(c * s)) * Real.exp (c₃ * s)) := by rw [hε]; ring
      _ ≤ ε₀ * κ₃ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 := by linarith
  have hεκ : ε * κ₁ * Real.exp (c₁ * s) ≤ κ.slot / 4 := by
    have h1 : Real.exp (-(c * s)) * Real.exp (c₁ * s) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    calc
      ε * κ₁ * Real.exp (c₁ * s) =
          ε₀ * κ₁ * (Real.exp (-(c * s)) * Real.exp (c₁ * s)) := by rw [hε]; ring
      _ ≤ ε₀ * κ₁ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ κ.slot / 4 := by linarith
  have hx₀o : complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius := hx₀.1.2
  have hx₀room : B.pointAt j.val x₀ ∈ smallPresRoom G g Y κ.cutoff κ.slot ν true p := hx₀.2.1
  obtain ⟨-, -, hx₀slots, -, -, -, -⟩ := hx₀room
  have hWx' : ∀ l : Fin m, j.val ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W :=
    fun l hl => hWx l (Fin.le_iff_val_le_val.mpr hl)
  have hsx' : ∀ l : Fin m, j.val ≤ l.val → |(flagScales (fastExtension D) x₀ l).re| ≤ s :=
    fun l hl => hsx l (Fin.le_iff_val_le_val.mpr hl)
  have hW0 : 0 < W := by linarith
  have hradC : ∀ C' : ℝ, 1 ≤ C' → C' ≤ C₀ →
      ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1) ≤ ε / (C' * W) ^ (m + 1) := by
    intro C' _ hCC
    exact div_le_div_of_nonneg_left hεpos.le (pow_pos (by positivity) _)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hCC hW0.le) _)
  have hinv₀ : ‖B.argument Q.inverseSlot x₀‖ ≤ (2 : ℝ) ^ (2 - p) := by
    have hZ := smallPreChart_inverse_mul_scale g ν hν x₀
    have hbin1 : (2 : ℝ) ^ (p - 2) ≤ ‖flagScales (fastExtension D) x₀ g.ratioNode‖ := hbin.1
    have h1 : ‖B.argument Q.inverseSlot x₀‖ *
        ‖flagScales (fastExtension D) x₀ g.ratioNode‖ = 1 := by
      rw [← norm_mul, hZ, norm_one]
    have h2 : (2 : ℝ) ^ (p - 2) * (2 : ℝ) ^ (2 - p) = 1 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    calc
      ‖B.argument Q.inverseSlot x₀‖ =
          ‖B.argument Q.inverseSlot x₀‖ * ((2 : ℝ) ^ (p - 2) * (2 : ℝ) ^ (2 - p)) := by
            rw [h2, mul_one]
      _ ≤ ‖B.argument Q.inverseSlot x₀‖ *
            (‖flagScales (fastExtension D) x₀ g.ratioNode‖ * (2 : ℝ) ^ (2 - p)) := by
            gcongr
      _ = (2 : ℝ) ^ (2 - p) := by rw [← mul_assoc, h1, one_mul]
  have hfacts : ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
      x ∈ (B.withRoomValue
          (smallPresWideRoom G g Y κ.cutoff κ.slot ν true p)
          (smallPresWideRoom_isOpen G g Y κ.cutoff κ.slot ν true p)
          (smallValue g Y word κ.cutoff κ.gevrey ν true p)
          (smallValue_analytic_wide G g I κ word ν true p)).extractDomain j.val ∧
      complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * κ.radius) ∧
      (∀ t, ‖(B.pointAt j.val x).1 t‖ ≤ 3 / 2 * κ.slot) ∧
      (∀ t, ‖B.factor t (complexOrdinaryPart x)‖ ≤ K₁) ∧
      (∀ l : Fin m, j.val ≤ l.val → |(flagScales (fastExtension D) x l).re| ≤ s + 1) ∧
      ‖(B.pointAt j.val x).1 Q.inverseSlot‖ ≤ (2 : ℝ) ^ (3 - p) ∧
      fastCoefficientPoint Y (complexOrdinaryPart x) ∈ smallCoefficientRoom G := by
    intro x hx
    have hd0 : ‖x - x₀‖ < ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1) := by
      rw [Metric.mem_ball, dist_eq_norm] at hx
      exact hx
    have hd : ‖x - x₀‖ < ε / (C₁ * W) ^ (m + 1) :=
      lt_of_lt_of_le hd0 (hradC C₁ hC₁ (le_max_left _ _))
    have hd3 : ‖x - x₀‖ < ε / (C₃ * W) ^ (m + 1) :=
      lt_of_lt_of_le hd0 (hradC C₃ hC₃ (le_max_right _ _))
    obtain ⟨hxo, hxb, -, -, -, hre, hfac, harg⟩ :=
      hmot j.val W s ε hW hs hεpos hε1 x₀ x hx₀o hWx' hsx' hd
    have hinvx : ‖(B.pointAt j.val x).1 Q.inverseSlot‖ ≤ (2 : ℝ) ^ (3 - p) := by
      have h1 : (B.pointAt j.val x).1 Q.inverseSlot = B.argument Q.inverseSlot x := by
        simp [FlagPresentation.pointAt, hlate]
      rw [h1]
      have h2 := hrel j.val W s ε hjret hW hs hεpos hε1 x₀ x hx₀o hWx' hsx' hd3
      have h3 := norm_sub_norm_le (B.argument Q.inverseSlot x) (B.argument Q.inverseSlot x₀)
      have h4 : ε * κ₃ * Real.exp (c₃ * s) * ‖B.argument Q.inverseSlot x₀‖ ≤
          ‖B.argument Q.inverseSlot x₀‖ := by
        have := norm_nonneg (B.argument Q.inverseSlot x₀)
        nlinarith
      have h5 : ‖B.argument Q.inverseSlot x‖ ≤ 2 * ‖B.argument Q.inverseSlot x₀‖ := by
        linarith
      have h6 : 2 * ‖B.argument Q.inverseSlot x₀‖ ≤ 2 * (2 : ℝ) ^ (2 - p) :=
        mul_le_mul_of_nonneg_left hinv₀ (by norm_num)
      have h7 : 2 * (2 : ℝ) ^ (2 - p) = (2 : ℝ) ^ (3 - p) := by
        have hpow : (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (2 - p) =
            (2 : ℝ) ^ ((1 : ℤ) + (2 - p)) :=
          (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) (1 : ℤ) (2 - p)).symm
        rw [zpow_one] at hpow
        rw [hpow]
        congr 1
        ring
      linarith
    have hslot : ∀ t, ‖(B.pointAt j.val x).1 t‖ ≤ 5 / 4 * κ.slot := by
      intro t
      by_cases he : B.Early j.val t
      · have h0 : (B.pointAt j.val x).1 t = 0 := by simp [FlagPresentation.pointAt, he]
        rw [h0, norm_zero]
        exact mul_nonneg (by norm_num) κ.slot_pos.le
      · have h1 : (B.pointAt j.val x).1 t = B.argument t x := by
          simp [FlagPresentation.pointAt, he]
        have h2 : (B.pointAt j.val x₀).1 t = B.argument t x₀ := by
          simp [FlagPresentation.pointAt, he]
        have h3 := hx₀slots t
        rw [h2] at h3
        rw [h1]
        have := norm_sub_norm_le (B.argument t x) (B.argument t x₀)
        linarith [harg t he]
    have hslot32 : ∀ t, ‖(B.pointAt j.val x).1 t‖ ≤ 3 / 2 * κ.slot :=
      fun t => (hslot t).trans (by nlinarith [κ.slot_pos])
    have hslot2 : ∀ t, ‖(B.pointAt j.val x).1 t‖ ≤ 2 * κ.slot :=
      fun t => (hslot t).trans (by nlinarith [κ.slot_pos])
    have hslotlt : ∀ t, ‖(B.pointAt j.val x).1 t‖ < 2 * κ.slot :=
      fun t => lt_of_le_of_lt (hslot t) (by nlinarith [κ.slot_pos])
    have hcoeff : fastCoefficientPoint Y (complexOrdinaryPart x) ∈ smallCoefficientRoom G :=
      κ.coefficient_cover _ (Metric.ball_subset_ball (by nlinarith [κ.radius_pos]) hxb)
    have hxb2 : complexOrdinaryPart x ∈
        Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
      Metric.closedBall_subset_closedBall (by nlinarith [κ.radius_pos])
        (Metric.ball_subset_closedBall hxb)
    have hunitRoom := smallPrefix_unit_room g κ (complexOrdinaryPart x) hxb2
    have hunit_ne : g.ratioUnit (fastExtension D) (complexOrdinaryPart x) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hunitRoom
      nlinarith [κ.cutoff_pos]
    have hθ0 := smallPrefix_correction_ne_zero g κ (B.pointAt j.val x).1 hslot2 0
    have hθ1 := smallPrefix_correction_ne_zero g κ (B.pointAt j.val x).1 hslot2 1
    have hnum : (∑ t, Q.numerator t (complexOrdinaryPart x) * (B.pointAt j.val x).1 t) =
        smallTheta g 0 (B.pointAt j.val x).1 := by
      simp [Q, fastPoleRatio, smallTheta]
    have hden : (∑ t, Q.denominator t (complexOrdinaryPart x) * (B.pointAt j.val x).1 t) =
        smallTheta g 1 (B.pointAt j.val x).1 := by
      simp [Q, fastPoleRatio, smallTheta, otherMixedClock]
    have hpt2 : (B.pointAt j.val x).2 = complexOrdinaryPart x := rfl
    have hnumNe : g.ratioUnit (fastExtension D) (complexOrdinaryPart x) *
        (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t (complexOrdinaryPart x) *
          (B.pointAt j.val x).1 t) ≠ 0 := by
      rw [show (fastPoleRatio g (fastExtension D)).numerator = Q.numerator from rfl, hnum]
      exact mul_ne_zero hunit_ne hθ0
    have hdenNe : 1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t
        (complexOrdinaryPart x) * (B.pointAt j.val x).1 t ≠ 0 := by
      rw [show (fastPoleRatio g (fastExtension D)).denominator = Q.denominator from rfl, hden]
      exact hθ1
    have hwide : B.pointAt j.val x ∈ smallPresWideRoom G g Y κ.cutoff κ.slot ν true p := by
      let y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n :=
        B.pointAt j.val x
      change y ∈ smallPresWideRoom G g Y κ.cutoff κ.slot ν true p
      have hy2 : y.2 = complexOrdinaryPart x := hpt2
      unfold smallPresWideRoom
      rw [Set.mem_ofPred_eq, hy2]
      exact ⟨hxo, smallPrefix_coeff128_sub_64 G hcoeff, hslotlt, hnumNe, hdenNe,
        (fun h => by cases h), hunitRoom⟩
    exact ⟨⟨hxo, hwide⟩, hxb, hslot32, hfac, hre, hinvx, hcoeff⟩
  obtain ⟨han, hbd⟩ := hball
    (smallPresWideRoom G g Y κ.cutoff κ.slot ν true p)
    (smallPresWideRoom_isOpen G g Y κ.cutoff κ.slot ν true p)
    (smallValue g Y word κ.cutoff κ.gevrey ν true p)
    (smallValue_analytic_wide G g I κ word ν true p)
    (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) s 1 hs zero_le_one
    (fun x hx => (hfacts x hx).1)
    (fun β hβm x hx => by
      obtain ⟨-, hxb, hslot, -, -, hinvx, hcoeff⟩ := hfacts x hx
      have hβ0 : β Q.inverseSlot = 0 := hβm.1 Q.inverseSlot hlate
      rw [one_mul]
      refine hMb β hβ0 p (B.pointAt j.val x) (Metric.ball_subset_closedBall hxb) hcoeff hslot ?_
      have hxb2 : (B.pointAt j.val x).2 ∈
          Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) := by
        have hpt : (B.pointAt j.val x).2 = complexOrdinaryPart x := rfl
        rw [hpt]
        exact Metric.closedBall_subset_closedBall (by nlinarith [κ.radius_pos])
          (Metric.ball_subset_closedBall hxb)
      exact smallPrefix_degree_ratio_le g κ p ‖(B.pointAt j.val x).1 Q.inverseSlot‖
        ‖g.ratioUnit (fastExtension D) (B.pointAt j.val x).2‖ (norm_nonneg _) hinvx
        (smallPrefix_unit_floor g κ _ hxb2))
    (fun x hx => (hfacts x hx).2.2.2.1)
    (fun x hx => (hfacts x hx).2.2.2.2.1)
  refine ⟨han, fun x hx => (hbd x hx).trans ?_⟩
  have : Real.exp (c₂ * s) ≤ Real.exp (c * s) := Real.exp_le_exp.mpr (by nlinarith)
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left this hM

end Hilbert16.MixedLayers
