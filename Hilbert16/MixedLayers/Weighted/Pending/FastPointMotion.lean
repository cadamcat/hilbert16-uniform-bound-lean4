import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalePerturb
import Hilbert16.OneRateLayers.Pending.InverseClockArgument
import Hilbert16.Retest.PrefixSupport
/-!
# The fast-damping chart data move little on small balls around a test input
-/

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
    {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 1}
    {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ) :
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

/-- On complex balls of radius `ε (C₀ W)^{-(m+1)}` about a point whose ordinary part lies in the inner chart ball and
whose scales from node `j` on are bounded by `W` and have real parts of modulus at most `s`: the ordinary part stays in
the chart data and the `3/2` ball, the endpoint amplitudes, state and parameter of the coefficient point move by at most
`ε`, the real parts of the scales from `j` on stay below `s + 1`, the factors are bounded by `K`, and the arguments that
are not extracted at `j` move by at most `ε κ₁ exp (c₁ s)`. Source: `08-mixed.tex:438–517,1138–1225`. -/
theorem fastPoint_motion {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (hν : 0 ≤ ν) :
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
        (∀ t, ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).factor t
          (complexOrdinaryPart x)‖ ≤ K) ∧
        ∀ t, ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t →
          ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t x -
            (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t x₀‖ ≤
              ε * κ₁ * Real.exp (c₁ * s) := by
  classical
  let Y := fastChartData A
  let E := fastExtension D
  let P := fastBasePres g Y (fastOmega_pos S) ν hν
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
  obtain ⟨Lp, hLp0, hLp⟩ := fast_coefficientPoint_lipschitz (A := A) (g := g) (Φ := Φ) κ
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

end Hilbert16.MixedLayers
