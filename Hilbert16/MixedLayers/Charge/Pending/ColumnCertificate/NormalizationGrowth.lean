import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.CauchyLogBound
import Hilbert16.MixedLayers.Charge.Pending.Motion
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.Pending.FlagScalesAnalytic
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.LogNormAlgebra
/-! # Logarithmic growth of ambient normalization jets -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}


open scoped Topology


/-- A coordinate projection of a complex point is holomorphic. -/
private theorem normalization_analyticAt_coordinate {N : ℕ} (l : Fin N) (x : ComplexSpace N) :
    AnalyticAt ℂ (fun y : ComplexSpace N => y l) x :=
  (ContinuousLinearMap.proj l : ComplexSpace N →L[ℂ] ℂ).analyticAt x

/-- The ordinary part of a complex point is holomorphic in the point. -/
private theorem normalization_analytic_ordinary (s : Set (ComplexSpace (n + k))) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) => complexOrdinaryPart x) s :=
  fun x _ => AnalyticAt.pi (fun j => normalization_analyticAt_coordinate (Fin.castAdd k j) x)

/-- The free part of a complex point is holomorphic in the point. -/
private theorem normalization_analytic_free (s : Set (ComplexSpace (n + k))) (l : Fin k) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) => complexFreePart x l) s :=
  fun x _ => normalization_analyticAt_coordinate (Fin.natAdd n l) x

/-- A background coordinate, read on the ordinary part, is holomorphic on the preimage
of the chart extension's domain. -/
private theorem normalization_analytic_background (E : FlagChartExtension D) (l : Fin m) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) => E.background (complexOrdinaryPart x) l)
      {x | complexOrdinaryPart x ∈ E.domain} :=
  (E.background_analytic l).comp (normalization_analytic_ordinary _) (fun _ hx => hx)

/-- One triangular scale step is holomorphic when the background, the free coordinates
and the previous scales are. A free node reads a free coordinate; a dependent node is
the exponential of a linear form in the later scales. -/
private theorem normalization_analytic_scaleStep {S : Set (ComplexSpace (n + k))}
    (B : ComplexSpace (n + k) → ComplexSpace m) (X : ComplexSpace (n + k) → ComplexSpace k)
    (Z : ComplexSpace (n + k) → Fin m → ℂ)
    (hB : ∀ j : Fin m, AnalyticOnNhd ℂ (fun x => B x j) S)
    (hX : ∀ l : Fin k, AnalyticOnNhd ℂ (fun x => X x l) S)
    (hZ : ∀ j : Fin m, AnalyticOnNhd ℂ (fun x => Z x j) S) (i : Fin m) :
    AnalyticOnNhd ℂ (fun x => flagScaleStep F (B x) (X x) (Z x) i) S := by
  by_cases h : i ∈ Set.range F.freeNode
  · have key : ∀ x, flagScaleStep F (B x) (X x) (Z x) i = X x (Classical.choose h) := by
      intro x
      simp only [flagScaleStep, h, ↓reduceDIte]
    simp only [key]
    exact hX _
  · have key : ∀ x, flagScaleStep F (B x) (X x) (Z x) i =
        Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z x j + B x i) := by
      intro x
      simp only [flagScaleStep, h, ↓reduceDIte]
    simp only [key]
    refine AnalyticOnNhd.cexp (AnalyticOnNhd.add ?_ (hB i))
    exact Finset.analyticOnNhd_fun_sum Finset.univ
      (fun j _ => analyticOnNhd_const.mul (hZ j))

/-- Every component of every iterate of the triangular scale system is holomorphic where
the ordinary part lies in the chart extension's domain. -/
private theorem normalization_analytic_scaleIterate (E : FlagChartExtension D) (j : ℕ) :
    ∀ i : Fin m, AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) =>
      (flagScaleStep F (E.background (complexOrdinaryPart x)) (complexFreePart x))^[j] 0 i)
      {x | complexOrdinaryPart x ∈ E.domain} := by
  induction j with
  | zero =>
    intro i
    simp only [Function.iterate_zero, id_eq, Pi.zero_apply]
    exact analyticOnNhd_const
  | succ j ih =>
    intro i
    simp only [Function.iterate_succ_apply']
    exact normalization_analytic_scaleStep (fun x => E.background (complexOrdinaryPart x))
      (fun x => complexFreePart x)
      (fun x => (flagScaleStep F (E.background (complexOrdinaryPart x))
        (complexFreePart x))^[j] 0)
      (fun l => normalization_analytic_background E l)
      (fun l => normalization_analytic_free _ l) ih i

/-- Each complex flag scale is holomorphic where the ordinary part lies in the chart domain. -/
private theorem normalization_analytic_flagScales (E : FlagChartExtension D) (i : Fin m) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) => flagScales E x i)
      {x | complexOrdinaryPart x ∈ E.domain} :=
  normalization_analytic_scaleIterate E m i

/-- The chart extension used by the charge chart has the same scales as the base extension:
restriction keeps the background function. -/
private theorem normalization_flagScales_eq (X : MixedChargeChart G c₀ word A) :
    flagScales X.extension = flagScales X.baseExtension := by
  funext x
  rfl

/-- The normalization exponential is holomorphic where the ordinary part lies in the
base extension's domain. -/
private theorem normalization_analytic_expSum (X : MixedChargeChart G c₀ word A) (e : Space m) :
    AnalyticOnNhd ℂ
      (fun x : ComplexSpace (n + k) =>
        Complex.exp (∑ l, (e l : ℂ) * flagScales X.baseExtension x l))
      {x | complexOrdinaryPart x ∈ X.baseExtension.domain} := by
  refine AnalyticOnNhd.cexp ?_
  refine Finset.analyticOnNhd_fun_sum Finset.univ ?_
  intro l _
  exact analyticOnNhd_const.mul (normalization_analytic_flagScales X.baseExtension l)

/-- On the nodes from the normalization band on, moving each scale by at most `1` increases
the real part of `∑ exponent · scale` by at most `∑ |exponent|`. Earlier exponents vanish. -/
private theorem normalization_scaleExponent_re_le (r : NormalizationRequest m) {s : ℝ}
    (_hs : 0 ≤ s) {Z Z₀ : Fin m → ℂ}
    (habs : ∀ l, r.band ≤ l → |(Z₀ l).re| ≤ s)
    (hmove : ∀ l, r.band ≤ l → ‖Z l - Z₀ l‖ ≤ 1) :
    (∑ l, (r.exponent l : ℂ) * Z l).re ≤ (∑ l, |r.exponent l|) * (s + 1) := by
  have hterm : ∀ l, ((r.exponent l : ℂ) * Z l).re ≤ |r.exponent l| * (s + 1) := by
    intro l
    by_cases hl : r.band ≤ l
    · have hsplit : (Z l).re = (Z₀ l).re + (Z l - Z₀ l).re := by
        conv_rhs => rw [← Complex.add_re]
        refine congrArg Complex.re ?_
        ring
      have habsdiff : |(Z l - Z₀ l).re| ≤ ‖Z l - Z₀ l‖ := Complex.abs_re_le_norm _
      have hre : |(Z l).re| ≤ s + 1 := by
        calc
          |(Z l).re| = |(Z₀ l).re + (Z l - Z₀ l).re| := by rw [hsplit]
          _ ≤ |(Z₀ l).re| + |(Z l - Z₀ l).re| := abs_add_le _ _
          _ ≤ |(Z₀ l).re| + ‖Z l - Z₀ l‖ := by gcongr
          _ ≤ s + 1 := by linarith [habs l hl, hmove l hl]
      have hmul : ((r.exponent l : ℂ) * Z l).re = r.exponent l * (Z l).re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hmul]
      have hprod : r.exponent l * (Z l).re ≤ |r.exponent l| * |(Z l).re| := by
        simpa [abs_mul] using le_abs_self (r.exponent l * (Z l).re)
      have hsize : |r.exponent l| * |(Z l).re| ≤ |r.exponent l| * (s + 1) := by
        gcongr
      linarith
    · have hzero : r.exponent l = 0 := r.no_earlier l (lt_of_not_ge hl)
      simp [hzero, abs_zero]
  calc
    (∑ l, (r.exponent l : ℂ) * Z l).re = ∑ l, ((r.exponent l : ℂ) * Z l).re :=
      Complex.re_sum _ _
    _ ≤ ∑ l, |r.exponent l| * (s + 1) := Finset.sum_le_sum fun l _ => hterm l
    _ = (∑ l, |r.exponent l|) * (s + 1) := by rw [← Finset.sum_mul]


/-- Cauchy estimates on exponentially shrinking balls give logarithmic jet growth linear in
the size parameter and the logarithm of the scale bound.
Use a Cauchy step `δ = r / (N + 1)` at the center for
`r = ε * exp (-c * s) / (C₀ * W) ^ q`. The jet norm is bounded by
`max 1 M * exp (c * s) * ((N + 1) / r) ^ N`, since `r ≤ 1` and `word.length ≤ N`.
Take logarithms. All constant terms are absorbed into `A`, and take `B` at least both
`(N + 1) * c` and `N * q`.
Source: `04-calculus.tex:90–158,245–313`. -/
private theorem normalization_expRadius_logJetBound {d : ℕ} (q N : ℕ) (C₀ ε M c : ℝ)
    (hC₀ : 1 ≤ C₀) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hM : 0 ≤ M) (hc : 0 ≤ c) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (W s : ℝ), 1 ≤ W → 0 ≤ s →
      ∀ (f : ComplexSpace d → ℂ) (x₀ : ComplexSpace d)
        (w : List (ComplexDerivativeSlot d)), w.length ≤ N →
        AnalyticOnNhd ℂ f (Metric.ball x₀ (ε * Real.exp (-(c * s)) / (C₀ * W) ^ q)) →
        (∀ x ∈ Metric.ball x₀ (ε * Real.exp (-(c * s)) / (C₀ * W) ^ q),
          ‖f x‖ ≤ M * Real.exp (c * s)) →
        logPlusNorm (complexIndependentJet w f x₀) ≤ A + B * s + B * Real.log W := by
  refine ⟨Real.log (max 1 M) + (N : ℝ) * Real.log ((N : ℝ) + 1) - (N : ℝ) * Real.log ε
      + (N : ℝ) * (q : ℝ) * Real.log C₀,
    ((N : ℝ) + 1) * c + (N : ℝ) * (q : ℝ), ?_, ?_, ?_⟩
  · have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have h1 : 0 ≤ Real.log (max 1 M) := Real.log_nonneg (le_max_left _ _)
    have h2 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
    have h3 : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε₁
    have h4 : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
    have h5 : 0 ≤ (N : ℝ) * Real.log ((N : ℝ) + 1) := mul_nonneg hN h2
    have h6 : (N : ℝ) * Real.log ε ≤ 0 := by nlinarith
    have h7 : 0 ≤ (N : ℝ) * (q : ℝ) * Real.log C₀ := mul_nonneg (mul_nonneg hN hq) h4
    linarith
  · have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    exact add_nonneg (mul_nonneg (by linarith) hc) (mul_nonneg hN hq)
  · intro W s hW hs f x₀ w hw hf hbnd
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hC : 0 < C₀ := by linarith
    have hW0 : 0 < W := by linarith
    have hs' : 0 ≤ c * s := mul_nonneg hc hs
    have hCW : 1 ≤ C₀ * W := one_le_mul_of_one_le_of_one_le hC₀ hW
    have hPpos : 0 < (C₀ * W) ^ q := pow_pos (mul_pos hC hW0) q
    have hP1 : 1 ≤ (C₀ * W) ^ q := one_le_pow₀ hCW
    have hexp_le : Real.exp (-(c * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-(c * s)) := Real.exp_pos _
    set r := ε * Real.exp (-(c * s)) / (C₀ * W) ^ q with hr_def
    have hr_pos : 0 < r := div_pos (mul_pos hε hexp_pos) hPpos
    have hr_le : r ≤ 1 := by
      rw [hr_def, div_le_one hPpos]
      have := mul_le_mul hε₁ hexp_le hexp_pos.le zero_le_one
      linarith
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hNne : (N : ℝ) + 1 ≠ 0 := hNpos.ne'
    set δ := r / ((N : ℝ) + 1) with hδ_def
    have hδ_pos : 0 < δ := div_pos hr_pos hNpos
    have hδ_mul : ((N : ℝ) + 1) * δ = r := by
      rw [hδ_def]
      field_simp
    have hlenR : (w.length : ℝ) ≤ N := by exact_mod_cast hw
    have hmem_pos : 0 < r - (w.length : ℝ) * δ := by
      have h := mul_le_mul_of_nonneg_right hlenR hδ_pos.le
      nlinarith
    have hmem : x₀ ∈ Metric.ball x₀ (r - (w.length : ℝ) * δ) := by
      rw [Metric.mem_ball, dist_self]
      exact hmem_pos
    have hcj := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball
      (R := r) (M := M * Real.exp (c * s)) hf hbnd w hδ_pos hmem
    set T : ℝ := ((N : ℝ) + 1) / r with hT_def
    have hT1 : 1 ≤ T := by
      rw [hT_def, one_le_div hr_pos]
      linarith
    have hT0 : 0 ≤ T := by linarith
    have hT_pos : 0 < T := by linarith
    have hδT : δ = T⁻¹ := by
      rw [hδ_def, hT_def, inv_div]
    have hmax_nonneg : 0 ≤ max 1 M * Real.exp (c * s) :=
      mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.exp_pos _).le
    have hjet_bd : ‖complexIndependentJet w f x₀‖ ≤ max 1 M * Real.exp (c * s) * T ^ N := by
      have e1 : M * Real.exp (c * s) / δ ^ w.length = M * Real.exp (c * s) * T ^ w.length := by
        rw [hδT, inv_pow, div_inv_eq_mul]
      have e2 : T ^ w.length ≤ T ^ N := pow_le_pow_right₀ hT1 hw
      have e3 : M * Real.exp (c * s) * T ^ w.length ≤ max 1 M * Real.exp (c * s) * T ^ N :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) e2
          (pow_nonneg hT0 _) hmax_nonneg
      linarith
    have hK1 : 1 ≤ max 1 M * Real.exp (c * s) * T ^ N := by
      have h1 : 1 ≤ max 1 M := le_max_left _ _
      have h2 : 1 ≤ Real.exp (c * s) := Real.one_le_exp hs'
      have h3 : 1 ≤ T ^ N := one_le_pow₀ hT1
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    have hlog_le : logPlusNorm (complexIndependentJet w f x₀) ≤
        Real.log (max 1 M * Real.exp (c * s) * T ^ N) := by
      unfold logPlusNorm
      apply Real.log_le_log
      · exact lt_of_lt_of_le one_pos (le_max_left _ _)
      · exact max_le hK1 hjet_bd
    have hmax_pos : 0 < max 1 M := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hlogK : Real.log (max 1 M * Real.exp (c * s) * T ^ N)
        = Real.log (max 1 M) + c * s + (N : ℝ) * Real.log T := by
      rw [Real.log_mul (mul_pos hmax_pos (Real.exp_pos _)).ne' (pow_pos hT_pos N).ne',
        Real.log_mul hmax_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
    have hlogT : Real.log T = Real.log ((N : ℝ) + 1) - Real.log r := by
      rw [hT_def, Real.log_div hNne hr_pos.ne']
    have hlogr : Real.log r = Real.log ε - c * s - (q : ℝ) * (Real.log C₀ + Real.log W) := by
      rw [hr_def, Real.log_div (mul_pos hε hexp_pos).ne' hPpos.ne',
        Real.log_mul hε.ne' hexp_pos.ne', Real.log_exp, Real.log_pow,
        Real.log_mul hC.ne' hW0.ne']
      ring
    have hlogW : 0 ≤ Real.log W := Real.log_nonneg hW
    refine le_trans hlog_le ?_
    rw [hlogK, hlogT, hlogr]
    nlinarith [mul_nonneg (mul_nonneg hN hq) hs,
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (N : ℝ) + 1) hc) hlogW]

/-- Perturbation of the triangular scale system on the nodes from `j` on: scales bounded by `W`
move by at most `δ (4 (1 + ∑|c|) W)^m` when the backgrounds and the free coordinates move by at most `δ`. -/
private theorem mixedFlagScaleVectorPerturb (F : FlagSignature m k) (j : Fin m)
    {B B' : ComplexSpace m} {X X' : ComplexSpace k} {W δ : ℝ} (hW : 1 ≤ W) (hδ : 0 ≤ δ)
    (hZ : ∀ l, j ≤ l → ‖flagScaleVector F B X l‖ ≤ W)
    (hB : ∀ l, ‖B' l - B l‖ ≤ δ)
    (hX : ∀ l, j ≤ F.freeNode l → ‖X' l - X l‖ ≤ δ)
    (hsmall : δ * (4 * (1 + ∑ i, ∑ l, |F.coefficient i l|) * W) ^ m ≤ 1) :
    ∀ l, j ≤ l → ‖flagScaleVector F B' X' l - flagScaleVector F B X l‖ ≤
      δ * (4 * (1 + ∑ i, ∑ l, |F.coefficient i l|) * W) ^ m := by
  classical
  have hiter : ∀ (B : ComplexSpace m) (X : ComplexSpace k) (r : ℕ) (i : Fin m), m - r ≤ i.val →
      (flagScaleStep F B X)^[r + 1] 0 i = (flagScaleStep F B X)^[r] 0 i := by
    intro B X r
    induction r with
    | zero =>
        intro i hi
        omega
    | succ r ih =>
        intro i hi
        let T := flagScaleStep F B X
        have hleft : (T^[r + 1 + 1] 0) i = T (T^[r + 1] 0) i := by
          exact congrFun (Function.iterate_succ_apply' T (r + 1) 0) i
        have hright : (T^[r + 1] 0) i = T (T^[r] 0) i := by
          exact congrFun (Function.iterate_succ_apply' T r 0) i
        rw [hleft, hright]
        change flagScaleStep F B X (T^[r + 1] 0) i =
          flagScaleStep F B X (T^[r] 0) i
        by_cases hfree : i ∈ Set.range F.freeNode
        · simp [flagScaleStep, hfree]
        · simp only [flagScaleStep, dite_eq_right hfree]
          apply congrArg Complex.exp
          apply congrArg (fun z : ℂ => z + B i)
          apply Finset.sum_congr rfl
          intro q _
          by_cases hqi : q ≤ i
          · have hzero := F.triangular i q hqi
            simp [hzero]
          · have hiq : i < q := lt_of_not_ge hqi
            have hq : m - r ≤ q.val := by
              have hval : i.val < q.val := by
                simpa only [Fin.lt_def] using hiq
              omega
            rw [ih q hq]
  have hfixed : ∀ (B : ComplexSpace m) (X : ComplexSpace k),
      flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
    intro B X
    have hstable : ∀ i : Fin m,
        (flagScaleStep F B X)^[m + 1] 0 i = (flagScaleStep F B X)^[m] 0 i := by
      intro i
      exact hiter B X m i (by omega)
    funext i
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable i
  have hdep : ∀ (B : ComplexSpace m) (X : ComplexSpace k) {i : Fin m},
      i ∉ Set.range F.freeNode →
      flagScaleVector F B X i =
        Complex.exp (∑ q, (F.coefficient i q : ℂ) * flagScaleVector F B X q + B i) := by
    intro B X i hi
    have h := congrFun (hfixed B X) i
    change flagScaleStep F B X (flagScaleVector F B X) i = _ at h
    simp [flagScaleStep, hi] at h
    exact h.symm
  have hfre : ∀ (B : ComplexSpace m) (X : ComplexSpace k) {i : Fin m}
      (hi : i ∈ Set.range F.freeNode),
      flagScaleVector F B X i = X (Classical.choose hi) := by
    intro B X i hi
    have h := congrFun (hfixed B X) i
    change flagScaleStep F B X (flagScaleVector F B X) i = _ at h
    simp [flagScaleStep, hi] at h
    exact h.symm
  let Sc : ℝ := ∑ i, ∑ q, |F.coefficient i q|
  let Q : ℝ := 4 * (1 + Sc) * W
  have hSc : 0 ≤ Sc := by positivity
  have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith [hW, hSc]
  have hQSc : 1 + Sc ≤ Q := by dsimp [Q]; nlinarith [hW, hSc]
  have hfactor : 2 * W * (1 + Sc) ≤ Q := by dsimp [Q]; nlinarith [hW, hSc]
  have hsmall' : δ * Q ^ m ≤ 1 := by simpa [Q, Sc] using hsmall
  have hstep : ∀ (r : ℕ) (i : Fin m), m - r ≤ i.val → j ≤ i →
      ‖flagScaleVector F B' X' i - flagScaleVector F B X i‖ ≤ δ * Q ^ (m - i.val) := by
    intro r
    induction r with
    | zero =>
        intro i hi hji
        omega
    | succ r ih =>
        intro i hi hji
        by_cases htail : m - r ≤ i.val
        · exact ih i htail hji
        · have hnew : i.val = m - (r + 1) := by omega
          by_cases hfree : i ∈ Set.range F.freeNode
          · let t := Classical.choose hfree
            have ht : F.freeNode t = i := Classical.choose_spec hfree
            rw [hfre B' X' hfree, hfre B X hfree]
            have hjt : j ≤ F.freeNode t := by simpa [ht] using hji
            have hXt := hX t hjt
            have hq : 1 ≤ Q ^ (m - i.val) := one_le_pow₀ hQ
            calc
              ‖X' t - X t‖ ≤ δ := hXt
              _ ≤ δ * Q ^ (m - i.val) := by nlinarith [hδ, hq]
          · let Z' : Fin m → ℂ := flagScaleVector F B' X'
            let Z : Fin m → ℂ := flagScaleVector F B X
            let d : ℕ := m - (i.val + 1)
            have hd : d + 1 = m - i.val := by dsimp [d]; omega
            have hrec : ∀ q : Fin m, i < q → ‖Z' q - Z q‖ ≤ δ * Q ^ (m - q.val) := by
              intro q hiq
              have htailq : m - r ≤ q.val := by
                have hval : i.val < q.val := by simpa only [Fin.lt_def] using hiq
                omega
              exact ih q htailq (le_trans hji (le_of_lt hiq))
            have hdep' := hdep B' X' hfree
            have hdep₀ := hdep B X hfree
            let U' : ℂ := ∑ q, (F.coefficient i q : ℂ) * Z' q + B' i
            let U : ℂ := ∑ q, (F.coefficient i q : ℂ) * Z q + B i
            let Δ : ℂ := U' - U
            have hU' : Z' i = Complex.exp U' := hdep'
            have hU : Z i = Complex.exp U := hdep₀
            have hΔeq : Δ =
                (∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)) + (B' i - B i) := by
              dsimp [Δ, U', U]
              have hsplit :
                  (∑ q, (F.coefficient i q : ℂ) * Z' q) + B' i -
                    ((∑ q, (F.coefficient i q : ℂ) * Z q) + B i) =
                    ((∑ q, (F.coefficient i q : ℂ) * Z' q) -
                      (∑ q, (F.coefficient i q : ℂ) * Z q)) + (B' i - B i) := by abel
              rw [hsplit, ← Finset.sum_sub_distrib]
              congr 1
              apply Finset.sum_congr rfl
              intro q _
              ring
            have hrowSum : ∑ q, |F.coefficient i q| ≤ Sc := by
              dsimp [Sc]
              exact Finset.single_le_sum
                (f := fun a : Fin m => ∑ q, |F.coefficient a q|)
                (fun a _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
                (Finset.mem_univ i)
            have hDeltaSum :
                ‖∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)‖ ≤
                  Sc * (δ * Q ^ d) := by
              calc
                ‖∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)‖ ≤
                    ∑ q, ‖(F.coefficient i q : ℂ) * (Z' q - Z q)‖ := norm_sum_le _ _
                _ ≤ ∑ q, |F.coefficient i q| * (δ * Q ^ d) := by
                    apply Finset.sum_le_sum
                    intro q _
                    by_cases hiq : i < q
                    · have hpow : m - q.val ≤ d := by
                        dsimp [d]
                        have hval : i.val < q.val := by simpa only [Fin.lt_def] using hiq
                        omega
                      have hbound := hrec q hiq
                      calc
                        ‖(F.coefficient i q : ℂ) * (Z' q - Z q)‖ =
                            |F.coefficient i q| * ‖Z' q - Z q‖ := by
                              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                        _ ≤ |F.coefficient i q| * (δ * Q ^ (m - q.val)) :=
                              mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
                        _ ≤ |F.coefficient i q| * (δ * Q ^ d) := by
                              gcongr
                    · have hqi : q ≤ i := le_of_not_gt hiq
                      have hzero := F.triangular i q hqi
                      simp [hzero]
                _ = (∑ q, |F.coefficient i q|) * (δ * Q ^ d) := by
                    rw [← Finset.sum_mul]
                _ ≤ Sc * (δ * Q ^ d) :=
                    mul_le_mul_of_nonneg_right hrowSum (by positivity)
            have hQpow : 1 ≤ Q ^ d := one_le_pow₀ hQ
            have hDeltabound : ‖Δ‖ ≤ (1 + Sc) * (δ * Q ^ d) := by
              rw [hΔeq]
              calc
                ‖(∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)) + (B' i - B i)‖ ≤
                    ‖∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)‖ + ‖B' i - B i‖ :=
                  norm_add_le _ _
                _ ≤ Sc * (δ * Q ^ d) + δ := add_le_add hDeltaSum (hB i)
                _ ≤ (1 + Sc) * (δ * Q ^ d) := by nlinarith [hδ, hSc, hQpow]
            have hdle : d + 1 ≤ m := by dsimp [d]; omega
            have hDeltaLeOne : ‖Δ‖ ≤ 1 := by
              calc
                ‖Δ‖ ≤ (1 + Sc) * (δ * Q ^ d) := hDeltabound
                _ ≤ Q * (δ * Q ^ d) :=
                    mul_le_mul_of_nonneg_right hQSc (by positivity)
                _ = δ * Q ^ (d + 1) := by rw [pow_succ]; ring
                _ ≤ δ * Q ^ m :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ hdle) hδ
                _ ≤ 1 := hsmall'
            have hdiff : Z' i - Z i = Z i * (Complex.exp Δ - 1) := by
              rw [hU', hU]
              have hUadd : U' = U + Δ := by dsimp [Δ]; ring
              rw [hUadd, Complex.exp_add]
              ring
            have hnormExp := Complex.norm_exp_sub_one_le hDeltaLeOne
            have hZi : ‖Z i‖ ≤ W := by simpa [Z] using hZ i hji
            calc
              ‖Z' i - Z i‖ = ‖Z i‖ * ‖Complex.exp Δ - 1‖ := by rw [hdiff, norm_mul]
              _ ≤ W * (2 * ‖Δ‖) :=
                  mul_le_mul hZi hnormExp (norm_nonneg _) (by positivity)
              _ ≤ W * (2 * ((1 + Sc) * (δ * Q ^ d))) := by gcongr
              _ = (2 * W * (1 + Sc)) * (δ * Q ^ d) := by ring
              _ ≤ Q * (δ * Q ^ d) :=
                  mul_le_mul_of_nonneg_right hfactor (by positivity)
              _ = δ * Q ^ (d + 1) := by rw [pow_succ]; ring
              _ = δ * Q ^ (m - i.val) := by rw [hd]
  intro i hji
  have h := hstep m i (by omega) hji
  have hpow : m - i.val ≤ m := by omega
  calc
    ‖flagScaleVector F B' X' i - flagScaleVector F B X i‖ ≤ δ * Q ^ (m - i.val) := h
    _ ≤ δ * Q ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ hpow) hδ

/-- An analytic function on a set containing a compact closed ball is Lipschitz on that ball. -/
private theorem mixedAnalyticLipschitzOnBall {β : Type*} [NormedAddCommGroup β]
    [NormedSpace ℂ β] [CompleteSpace β] {f : ComplexSpace n → β} {U : Set (ComplexSpace n)}
    (hf : AnalyticOnNhd ℂ f U) {r : ℝ}
    (hsub : Metric.closedBall (complexify b) r ⊆ U) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ w ∈ Metric.closedBall (complexify b) r,
      ∀ w' ∈ Metric.closedBall (complexify b) r, ‖f w - f w'‖ ≤ L * ‖w - w'‖ := by
  let s := Metric.closedBall (complexify b) r
  have hs : IsCompact s := isCompact_closedBall _ _
  have hloc : LocallyLipschitzOn s f := by
    intro w hw
    obtain ⟨K, t, ht, hK⟩ := (hf w (hsub hw)).contDiffAt.exists_lipschitzOnWith
    exact ⟨K, s ∩ t, inter_mem_nhdsWithin _ ht, hK.mono Set.inter_subset_right⟩
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hloc
  refine ⟨(K : ℝ), by positivity, ?_⟩
  intro w hw w' hw'
  have h := (lipschitzOnWith_iff_dist_le_mul.mp hK) w hw w' hw'
  simpa only [dist_eq_norm] using h

/-- A Lipschitz estimate on a ball transports to the `ε`-budget. -/
private theorem mixedMotionLeOfLipschitz {β : Type} [NormedAddCommGroup β] [NormedSpace ℂ β]
    {M ε C₀ : ℝ} {w w₀ : ComplexSpace n} {x x₀ : ComplexSpace (n + k)}
    {f : ComplexSpace n → β} {Lf : ℝ}
    (hlip : ‖f w - f w₀‖ ≤ Lf * ‖w - w₀‖) (hLf : Lf ≤ M) (hM : 0 ≤ M)
    (hww₀ : ‖w - w₀‖ ≤ ‖x - x₀‖) (hxε : ‖x - x₀‖ ≤ ε / C₀)
    (hMC : M ≤ C₀) (hC₀ : 0 < C₀) (hε : 0 ≤ ε) : ‖f w - f w₀‖ ≤ ε := by
  calc
    ‖f w - f w₀‖ ≤ Lf * ‖w - w₀‖ := hlip
    _ ≤ M * ‖w - w₀‖ := mul_le_mul_of_nonneg_right hLf (norm_nonneg _)
    _ ≤ M * ‖x - x₀‖ := mul_le_mul_of_nonneg_left hww₀ hM
    _ ≤ M * (ε / C₀) := mul_le_mul_of_nonneg_left hxε hM
    _ = ε * (M / C₀) := by ring
    _ ≤ ε * 1 := by
        apply mul_le_mul_of_nonneg_left _ hε
        exact (div_le_one hC₀).2 hMC
    _ = ε := by ring

/-- The complexified coefficient layout of a mixed certificate, as a continuous linear map. -/
private noncomputable def mixedLayoutCLM {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) : ComplexSpace a →L[ℂ] (ℂ × ℂ) × MixedCoefficientPoint S :=
  LinearMap.toContinuousLinearMap
    { toFun := mixedComplexLayout C
      map_add' := by
        intro x y
        simp [mixedComplexLayout, Finset.sum_add_distrib, add_smul]
      map_smul' := by
        intro c x
        simp [mixedComplexLayout, Finset.smul_sum, smul_smul] }

/-- The coefficient point of the bounded arguments of chart data is holomorphic on the chart domain. -/
private theorem analyticOnNhd_mixedBoundedPoint {m n k a : ℕ} {F : FlagSignature m k}
    {b : Space n} {D : RealFlagCoordinates F n b} {S : MixedSpec} {K : ScalarKernel a}
    {C : MixedCertificate K S} {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (Y : MixedChartData A E) :
    AnalyticOnNhd ℂ
      (fun w : ComplexSpace n => (mixedComplexLayout C (fun j => (Y.bounded j).value w)).2)
      Y.ordinaryDomain := by
  classical
  intro w hw
  have hbounded : ∀ j : Fin a, w ∈ (Y.bounded j).domain := by
    intro j
    have h := hw
    rw [MixedChartData.ordinaryDomain] at h
    exact Set.mem_iInter.mp h.2 j
  have hboundedValues : AnalyticAt ℂ
      (fun w : ComplexSpace n => fun j : Fin a => (Y.bounded j).value w) w := by
    refine analyticAt_pi_iff.mpr ?_
    intro j
    exact (Y.bounded j).analytic w (hbounded j)
  have hlayout : AnalyticAt ℂ
      (fun w : ComplexSpace n => mixedComplexLayout C (fun j => (Y.bounded j).value w)) w :=
    (mixedLayoutCLM C).analyticAt _ |>.comp hboundedValues
  exact analyticAt_snd.comp hlayout

set_option maxHeartbeats 2000000 in
/-- On complex balls of radius `ε (C₀ W)^{-(m+1)}` about a point whose ordinary part lies in the chart ball and whose
scales from node `j` on are bounded by `W`, the ordinary part stays in the base chart data and the inner chart ball and the coefficient point,
both clock values and the scales from node `j` on move by at most `ε`. -/
private theorem normalization_point_motion (X : MixedChargeChart G c₀ word A) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (j : Fin m) (W ε : ℝ), 1 ≤ W → 0 < ε → ε ≤ 1 →
      ∀ x₀ x : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) X.radius →
        (∀ l, j ≤ l → ‖flagScales X.extension x₀ l‖ ≤ W) →
        ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) →
        complexOrdinaryPart x ∈ X.baseData.ordinaryDomain ∧
        complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * X.radius) ∧
        ‖(X.data.point x).2 - (X.data.point x₀).2‖ ≤ ε ∧
        (∀ i, ‖(X.data.clock i).value (complexOrdinaryPart x) -
          (X.data.clock i).value (complexOrdinaryPart x₀)‖ ≤ ε) ∧
        ∀ l, j ≤ l → ‖flagScales X.extension x l - flagScales X.extension x₀ l‖ ≤ ε := by
  classical
  let E : FlagChartExtension D := X.baseExtension
  let Y : MixedChartData A E := X.baseData
  let ρ : ℝ := X.radius
  have hρ : 0 < ρ := X.radius_pos
  have hρne : ρ ≠ 0 := hρ.ne'
  have hball4 : Metric.ball (complexify b) (4 * ρ) ⊆ Y.ordinaryDomain := X.ball_inside
  have hsub : Metric.closedBall (complexify b) (2 * ρ) ⊆ Y.ordinaryDomain :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball4
  have hsubE : Metric.closedBall (complexify b) (2 * ρ) ⊆ E.domain := by
    intro w hw
    have h := hsub hw
    rw [MixedChartData.ordinaryDomain] at h
    exact h.1.1.1
  have hsubClock : ∀ i : Fin 2,
      Metric.closedBall (complexify b) (2 * ρ) ⊆ (Y.clock i).domain := by
    intro i w hw
    have h := hsub hw
    rw [MixedChartData.ordinaryDomain] at h
    fin_cases i
    · exact h.1.1.2
    · exact h.1.2
  have hsubBounded : ∀ j : Fin a,
      Metric.closedBall (complexify b) (2 * ρ) ⊆ (Y.bounded j).domain := by
    intro j w hw
    have h := hsub hw
    rw [MixedChartData.ordinaryDomain] at h
    exact Set.mem_iInter.mp h.2 j
  choose Lbg hLbg using fun l : Fin m =>
    mixedAnalyticLipschitzOnBall (n := n) (b := b) (f := fun w => E.background w l)
      (hf := E.background_analytic l) (hsub := hsubE)
  choose Lclock hLclock using fun i : Fin 2 =>
    mixedAnalyticLipschitzOnBall (n := n) (b := b) (f := (Y.clock i).value)
      (hf := (Y.clock i).analytic) (hsub := hsubClock i)
  choose Lbd hLbd using fun j : Fin a =>
    mixedAnalyticLipschitzOnBall (n := n) (b := b) (f := (Y.bounded j).value)
      (hf := (Y.bounded j).analytic) (hsub := hsubBounded j)
  choose Lpt hLpt using
    mixedAnalyticLipschitzOnBall (n := n) (b := b)
      (f := fun w : ComplexSpace n => (mixedComplexLayout C (fun j => (Y.bounded j).value w)).2)
      (hf := analyticOnNhd_mixedBoundedPoint Y) (hsub := hsub)
  have hS1 : 0 ≤ ∑ l : Fin m, Lbg l := Finset.sum_nonneg fun l _ => (hLbg l).1
  have hS2 : 0 ≤ ∑ i : Fin 2, Lclock i := Finset.sum_nonneg fun i _ => (hLclock i).1
  have hS3 : 0 ≤ ∑ j : Fin a, Lbd j := Finset.sum_nonneg fun j _ => (hLbd j).1
  have hS4 : 0 ≤ Lpt := hLpt.1
  let L : ℝ := (∑ l : Fin m, Lbg l) + (∑ i : Fin 2, Lclock i) + (∑ j : Fin a, Lbd j) + Lpt
  have hLnonneg : 0 ≤ L := by dsimp [L]; linarith
  have hLbg_le : ∀ l : Fin m, Lbg l ≤ L := by
    intro l
    have hsingle : Lbg l ≤ ∑ q : Fin m, Lbg q :=
      Finset.single_le_sum (f := Lbg) (fun q _ => (hLbg q).1) (Finset.mem_univ l)
    dsimp [L]
    linarith
  have hLclock_le : ∀ i : Fin 2, Lclock i ≤ L := by
    intro i
    have hsingle : Lclock i ≤ ∑ q : Fin 2, Lclock q :=
      Finset.single_le_sum (f := Lclock) (fun q _ => (hLclock q).1) (Finset.mem_univ i)
    dsimp [L]
    linarith
  have hLbd_le : ∀ j : Fin a, Lbd j ≤ L := by
    intro j
    have hsingle : Lbd j ≤ ∑ q : Fin a, Lbd q :=
      Finset.single_le_sum (f := Lbd) (fun q _ => (hLbd q).1) (Finset.mem_univ j)
    dsimp [L]
    linarith
  have hLpt_le : Lpt ≤ L := by dsimp [L]; linarith
  let Sc : ℝ := ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|
  have hSc : 0 ≤ Sc := by
    dsimp [Sc]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  let C₀ : ℝ := max 1 (max (L + 1) (4 * (1 + Sc) * (L + 1)) + 2 * ρ⁻¹ + 1)
  have hC₀1 : 1 ≤ C₀ := le_max_left _ _
  have hC₀big : max (L + 1) (4 * (1 + Sc) * (L + 1)) + 2 * ρ⁻¹ + 1 ≤ C₀ := le_max_right _ _
  have hρinv : 0 ≤ ρ⁻¹ := by positivity
  have hC₀L : L + 1 ≤ C₀ := by
    have h1 := le_max_left (L + 1) (4 * (1 + Sc) * (L + 1))
    linarith
  have hC₀4 : 4 * (1 + Sc) * (L + 1) ≤ C₀ := by
    have h1 := le_max_right (L + 1) (4 * (1 + Sc) * (L + 1))
    linarith
  have hM0 : 0 ≤ max (L + 1) (4 * (1 + Sc) * (L + 1)) :=
    le_trans (show (0 : ℝ) ≤ L + 1 by linarith) (le_max_left _ _)
  have hC₀ρ : 2 * ρ⁻¹ ≤ C₀ := by linarith
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀1
  have hLC₀ : L ≤ C₀ := by linarith
  have hinvC₀ : 1 / C₀ ≤ ρ / 2 := by
    rw [div_le_iff₀ hC₀pos]
    have h1 : ρ / 2 * (2 * ρ⁻¹) = 1 := by field_simp
    have h2 : ρ / 2 * (2 * ρ⁻¹) ≤ ρ / 2 * C₀ :=
      mul_le_mul_of_nonneg_left hC₀ρ (by positivity)
    linarith
  refine ⟨C₀, hC₀1, ?_⟩
  intro j W ε hW hε hε1 x₀ x hx₀ hZ hclose
  let w : ComplexSpace n := complexOrdinaryPart x
  let w₀ : ComplexSpace n := complexOrdinaryPart x₀
  have hordcoord : ∀ q : Fin n, ‖w q - w₀ q‖ ≤ ‖x - x₀‖ := by
    intro q
    have h := norm_le_pi_norm (x - x₀) (Fin.castAdd k q)
    simpa [w, w₀, complexOrdinaryPart, Pi.sub_apply] using h
  have hordnorm : ‖w - w₀‖ ≤ ‖x - x₀‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hordcoord
  have hbase1 : 1 ≤ C₀ * W := by nlinarith
  have hden_ge : C₀ ≤ (C₀ * W) ^ (m + 1) := by
    have h1 : C₀ ≤ C₀ * W := by
      calc C₀ = C₀ * 1 := by ring
        _ ≤ C₀ * W := by gcongr
    have h2 : C₀ * W ≤ (C₀ * W) ^ (m + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hbase1)
    linarith
  have hdist : ‖x - x₀‖ < ε / C₀ :=
    lt_of_lt_of_le hclose (div_le_div_of_nonneg_left hε.le hC₀pos hden_ge)
  have hxε : ‖x - x₀‖ ≤ ε / C₀ := le_of_lt hdist
  have hεC₀div : ε / C₀ ≤ 1 / C₀ := div_le_div_of_nonneg_right hε1 hC₀pos.le
  have hεC₀ρ : ε / C₀ ≤ ρ / 2 := le_trans hεC₀div hinvC₀
  have hordmoveρ : ‖w - w₀‖ < ρ / 2 := lt_of_le_of_lt hordnorm (lt_of_lt_of_le hdist hεC₀ρ)
  have hw₀ball : w₀ ∈ Metric.ball (complexify b) ρ := hx₀
  have hw₀_closed : w₀ ∈ Metric.closedBall (complexify b) (2 * ρ) :=
    Metric.mem_closedBall.mpr (by have := Metric.mem_ball.mp hw₀ball; linarith)
  have hw32 : w ∈ Metric.ball (complexify b) (3 / 2 * ρ) := by
    rw [Metric.mem_ball]
    have h1 : dist w₀ (complexify b) < ρ := Metric.mem_ball.mp hw₀ball
    have h2 : dist w w₀ < ρ / 2 := by rw [dist_eq_norm]; exact hordmoveρ
    calc dist w (complexify b) ≤ dist w w₀ + dist w₀ (complexify b) := dist_triangle _ _ _
      _ < ρ / 2 + ρ := by linarith
      _ = 3 / 2 * ρ := by ring
  have hw_closed : w ∈ Metric.closedBall (complexify b) (2 * ρ) :=
    Metric.mem_closedBall.mpr (by have := Metric.mem_ball.mp hw32; linarith)
  have hw_dom : w ∈ Y.ordinaryDomain := by
    have hw4 : w ∈ Metric.ball (complexify b) (4 * ρ) :=
      Metric.ball_subset_ball (by linarith) hw32
    exact hball4 hw4
  have hptmove : ‖(mixedComplexLayout C (fun j => (Y.bounded j).value w)).2 -
      (mixedComplexLayout C (fun j => (Y.bounded j).value w₀)).2‖ ≤ ε :=
    mixedMotionLeOfLipschitz (M := L) (ε := ε) (C₀ := C₀) (w := w) (w₀ := w₀) (x := x) (x₀ := x₀)
      (f := fun v : ComplexSpace n => (mixedComplexLayout C (fun j => (Y.bounded j).value v)).2)
      (hLpt.2 w hw_closed w₀ hw₀_closed) hLpt_le hLnonneg hordnorm hxε hLC₀ hC₀pos hε.le
  have hclockmove : ∀ i : Fin 2, ‖(Y.clock i).value w - (Y.clock i).value w₀‖ ≤ ε := fun i =>
    mixedMotionLeOfLipschitz (M := L) (ε := ε) (C₀ := C₀) (w := w) (w₀ := w₀) (x := x) (x₀ := x₀)
      (f := (Y.clock i).value) ((hLclock i).2 w hw_closed w₀ hw₀_closed) (hLclock_le i) hLnonneg
      hordnorm hxε hLC₀ hC₀pos hε.le
  let δ : ℝ := (L + 1) * ‖x - x₀‖
  have hδ : 0 ≤ δ := mul_nonneg (by linarith) (norm_nonneg _)
  have hδ_den : δ ≤ (L + 1) * (ε / (C₀ * W) ^ (m + 1)) :=
    mul_le_mul_of_nonneg_left (le_of_lt hclose) (by linarith)
  have hZpert : ∀ l, j ≤ l → ‖flagScaleVector F (E.background w₀) (complexFreePart x₀) l‖ ≤ W :=
    fun l hl => hZ l hl
  have hBpert : ∀ l, ‖E.background w l - E.background w₀ l‖ ≤ δ := by
    intro l
    have hlip := (hLbg l).2 w hw_closed w₀ hw₀_closed
    have hLfL : Lbg l ≤ L + 1 := by linarith [hLbg_le l]
    calc ‖E.background w l - E.background w₀ l‖ ≤ Lbg l * ‖w - w₀‖ := hlip
      _ ≤ (L + 1) * ‖x - x₀‖ := by
          apply mul_le_mul hLfL hordnorm (norm_nonneg _)
          linarith
      _ = δ := rfl
  have hXpert : ∀ t : Fin k, j ≤ F.freeNode t →
      ‖complexFreePart x t - complexFreePart x₀ t‖ ≤ δ := by
    intro t _
    have hcoord : ‖complexFreePart x t - complexFreePart x₀ t‖ ≤ ‖x - x₀‖ := by
      have h := norm_le_pi_norm (x - x₀) (Fin.natAdd n t)
      simpa [complexFreePart, Pi.sub_apply] using h
    have h1 : ‖x - x₀‖ ≤ δ := by
      have hcoef : 1 ≤ L + 1 := by linarith
      calc ‖x - x₀‖ = 1 * ‖x - x₀‖ := by ring
        _ ≤ (L + 1) * ‖x - x₀‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
        _ = δ := rfl
    linarith
  have hQle : 4 * (1 + Sc) * W ≤ C₀ * W := by
    have h4 : 4 * (1 + Sc) ≤ C₀ := by
      have h1 : 4 * (1 + Sc) ≤ 4 * (1 + Sc) * (L + 1) := by
        have hcoef : 1 ≤ L + 1 := by linarith
        calc 4 * (1 + Sc) = 4 * (1 + Sc) * 1 := by ring
          _ ≤ 4 * (1 + Sc) * (L + 1) := by gcongr
      linarith
    exact mul_le_mul_of_nonneg_right h4 (by linarith)
  have hQm : (4 * (1 + Sc) * W) ^ m ≤ (C₀ * W) ^ m :=
    pow_le_pow_left₀ (by positivity) hQle m
  have hδQ_le : δ * (4 * (1 + Sc) * W) ^ m ≤ ε := by
    have hstep1 : δ * (4 * (1 + Sc) * W) ^ m ≤
        ((L + 1) * (ε / (C₀ * W) ^ (m + 1))) * (C₀ * W) ^ m :=
      mul_le_mul hδ_den hQm (by positivity) (by positivity)
    have hkey : ((L + 1) * (ε / (C₀ * W) ^ (m + 1))) * (C₀ * W) ^ m =
        ε * ((L + 1) / (C₀ * W)) := by
      rw [pow_succ]
      field_simp
    rw [hkey] at hstep1
    have hL1 : L + 1 ≤ C₀ * W := by
      have h2 : C₀ ≤ C₀ * W := by
        calc C₀ = C₀ * 1 := by ring
          _ ≤ C₀ * W := by gcongr
      linarith
    have hfrac : (L + 1) / (C₀ * W) ≤ 1 := (div_le_one (by linarith)).2 hL1
    calc δ * (4 * (1 + Sc) * W) ^ m ≤ ε * ((L + 1) / (C₀ * W)) := hstep1
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hfrac hε.le
      _ = ε := by ring
  have hsmallpert : δ * (4 * (1 + Sc) * W) ^ m ≤ 1 := le_trans hδQ_le hε1
  have hpert := mixedFlagScaleVectorPerturb F j hW hδ hZpert hBpert hXpert hsmallpert
  have hscalemove : ∀ l, j ≤ l → ‖flagScales X.extension x l - flagScales X.extension x₀ l‖ ≤ ε := by
    intro l hl
    have h := hpert l hl
    have hconv : flagScales X.extension x l - flagScales X.extension x₀ l =
        flagScaleVector F (E.background w) (complexFreePart x) l -
          flagScaleVector F (E.background w₀) (complexFreePart x₀) l := rfl
    rw [hconv]
    exact le_trans h hδQ_le
  exact ⟨hw_dom, hw32, hptmove, fun i => hclockmove i, fun l hl => hscalemove l hl⟩

/-- Normalization jets grow linearly in a bound for the retained real parts and logarithmic sizes.
Take `C₀` from point_motion and use its ball at band r.band, ε=1 and W=exp(s).
The retained scales move by at most 1. With c=∑l |r.exponent l| and r.no_earlier,
the real exponent on this ball is at most c*(s+1). Thus the function is holomorphic
there (use baseExtension, whose scales are definitionally the same, and the ordinary-domain
clause of point_motion) and bounded by exp(c)*exp(c*s). Apply
exists_exponentialRadius_logJetBound with c=0 for the radius and a size-dependent bound,
or its direct Cauchy proof; a smaller radius exp(-c*s)/(C₀*exp(s))^(m+1) lets its
stated c be reused directly. Absorb its constants into K.
Source: `04-calculus.tex:95–109,245–313,315–354`. -/
theorem MixedChargeChart.normalization_logJetBound (X : MixedChargeChart G c₀ word A)
    (r : NormalizationRequest m) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ℝ), 0 ≤ s → ∀ x₀ : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) X.radius →
      (∀ l, r.band ≤ l → |(flagScales X.extension x₀ l).re| +
        logPlusNorm (flagScales X.extension x₀ l) ≤ s) →
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        logPlusNorm (complexIndependentJet w
          (fun x => Complex.exp (∑ l, (r.exponent l : ℂ) * flagScales X.extension x l)) x₀) ≤
          K * s + K := by

  obtain ⟨C₀, hC₀, hmotion⟩ := normalization_point_motion X
  let c : ℝ := ∑ l : Fin m, |r.exponent l|
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let M : ℝ := Real.exp c
  have hM : 0 ≤ M := (Real.exp_pos _).le
  obtain ⟨Aa, Bb, hAa, hBb, hjet⟩ :=
    normalization_expRadius_logJetBound (d := n + k) (m + 1) N C₀ (1 : ℝ) M c
      hC₀ (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 1) hM hc
  refine ⟨Aa + 2 * Bb + 1, by linarith, ?_⟩
  intro s hs x₀ hx₀ hscale w hw
  have hW : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hnorm : ∀ l, r.band ≤ l → ‖flagScales X.extension x₀ l‖ ≤ Real.exp s := by
    intro l hl
    have hlog : logPlusNorm (flagScales X.extension x₀ l) ≤ s := by
      linarith [abs_nonneg (flagScales X.extension x₀ l).re, hscale l hl]
    calc
      ‖flagScales X.extension x₀ l‖ ≤ max 1 ‖flagScales X.extension x₀ l‖ := le_max_right _ _
      _ = Real.exp (logPlusNorm (flagScales X.extension x₀ l)) := by
        rw [logPlusNorm, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
      _ ≤ Real.exp s := Real.exp_le_exp.mpr hlog
  have hreal : ∀ l, r.band ≤ l → |(flagScales X.extension x₀ l).re| ≤ s := by
    intro l hl
    have hlog : 0 ≤ logPlusNorm (flagScales X.extension x₀ l) :=
      Real.log_nonneg (le_max_left _ _)
    linarith [hscale l hl]
  let f : ComplexSpace (n + k) → ℂ :=
    fun x => Complex.exp (∑ l, (r.exponent l : ℂ) * flagScales X.extension x l)
  have hdom : X.baseData.ordinaryDomain ⊆ X.baseExtension.domain := by
    intro z hz
    rw [MixedChartData.ordinaryDomain] at hz
    exact hz.1.1.1
  have hball_big : Metric.ball x₀ (1 / (C₀ * Real.exp s) ^ (m + 1)) ⊆
      {x | complexOrdinaryPart x ∈ X.baseExtension.domain} := by
    intro x hx
    have hlt : ‖x - x₀‖ < 1 / (C₀ * Real.exp s) ^ (m + 1) := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hx
    have hmv := hmotion r.band (Real.exp s) 1 hW (by norm_num) (by norm_num) x₀ x hx₀ hnorm hlt
    exact hdom hmv.1
  have hrad_le : 1 * Real.exp (-(c * s)) / (C₀ * Real.exp s) ^ (m + 1) ≤
      1 / (C₀ * Real.exp s) ^ (m + 1) := by
    have hden : 0 < (C₀ * Real.exp s) ^ (m + 1) := by positivity
    rw [div_le_div_iff_of_pos_right hden]
    have hexp : Real.exp (-(c * s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc hs))
    nlinarith
  have hsub : Metric.ball x₀ (1 * Real.exp (-(c * s)) / (C₀ * Real.exp s) ^ (m + 1)) ⊆
      Metric.ball x₀ (1 / (C₀ * Real.exp s) ^ (m + 1)) :=
    Metric.ball_subset_ball hrad_le
  have hana_big : AnalyticOnNhd ℂ f
      (Metric.ball x₀ (1 / (C₀ * Real.exp s) ^ (m + 1))) := by
    have hbase := (normalization_analytic_expSum X r.exponent).mono hball_big
    simpa [f, normalization_flagScales_eq] using hbase
  have ha : AnalyticOnNhd ℂ f
      (Metric.ball x₀ (1 * Real.exp (-(c * s)) / (C₀ * Real.exp s) ^ (m + 1))) :=
    hana_big.mono hsub
  have hbound_big : ∀ x ∈ Metric.ball x₀ (1 / (C₀ * Real.exp s) ^ (m + 1)),
      ‖f x‖ ≤ M * Real.exp (c * s) := by
    intro x hx
    have hlt : ‖x - x₀‖ < 1 / (C₀ * Real.exp s) ^ (m + 1) := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hx
    have hmv := hmotion r.band (Real.exp s) 1 hW (by norm_num) (by norm_num) x₀ x hx₀ hnorm hlt
    rcases hmv with ⟨hxOrd, hxball, _hcoeff, _hclock, hscaleMove⟩
    have hre := normalization_scaleExponent_re_le r hs
      (Z := fun l => flagScales X.extension x l)
      (Z₀ := fun l => flagScales X.extension x₀ l) hreal hscaleMove
    have hnorm_exp : ‖f x‖ = Real.exp (∑ l, (r.exponent l : ℂ) * flagScales X.extension x l).re := by
      simp only [f, Complex.norm_exp]
    rw [hnorm_exp]
    have hle : (∑ l, (r.exponent l : ℂ) * flagScales X.extension x l).re ≤ c * (s + 1) := by
      simpa [c] using hre
    have hexp_le : Real.exp (∑ l, (r.exponent l : ℂ) * flagScales X.extension x l).re ≤
        Real.exp (c * (s + 1)) := Real.exp_le_exp.mpr hle
    have hsplit : Real.exp (c * (s + 1)) = M * Real.exp (c * s) := by
      dsimp [M]
      rw [show c * (s + 1) = c + c * s by ring, Real.exp_add]
    linarith
  have hb : ∀ x ∈ Metric.ball x₀ (1 * Real.exp (-(c * s)) / (C₀ * Real.exp s) ^ (m + 1)),
      ‖f x‖ ≤ M * Real.exp (c * s) :=
    fun x hx => hbound_big x (hsub hx)
  have h := hjet (Real.exp s) s hW hs f x₀ w hw ha hb
  rw [Real.log_exp] at h
  nlinarith

end Hilbert16.MixedLayers
