import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ChartBounds
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalePerturb
/-!
# The chart data move little on small balls around a test input
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem mixed_lipschitz_of_bounded_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → ℂ} {c : E} {R M : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hM : ∀ x ∈ Metric.ball c R, ‖f x‖ ≤ M)
    {x y : E} (hx : x ∈ Metric.closedBall c (R / 2))
    (hy : y ∈ Metric.closedBall c (R / 2)) :
    ‖f x - f y‖ ≤ (4 * M / R) * ‖x - y‖ := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM c (Metric.mem_ball_self hR))
  by_cases hxy : x = y
  · subst hxy
    simp
  have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hx' : ‖x - c‖ ≤ R / 2 := by
    rw [← dist_eq_norm]
    exact hx
  have hy' : ‖y - c‖ ≤ R / 2 := by
    rw [← dist_eq_norm]
    exact hy
  set r : ℝ := (R / 2) / ‖x - y‖ with hr
  have hrpos : 0 < r := div_pos (by linarith) hd
  set ψ : ℂ → ℂ := fun z => f (y + z • (x - y)) with hψ
  have hline : ∀ z ∈ Metric.ball (0 : ℂ) r, y + z • (x - y) ∈ Metric.ball c R := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖z • (x - y)‖ < R / 2 := by
      rw [norm_smul]
      have := mul_lt_mul_of_pos_right hz hd
      rwa [hr, div_mul_cancel₀ _ hd.ne'] at this
    calc
      ‖y + z • (x - y) - c‖ = ‖(y - c) + z • (x - y)‖ := by congr 1 <;> abel
      _ ≤ ‖y - c‖ + ‖z • (x - y)‖ := norm_add_le _ _
      _ < R := by linarith
  by_cases hr1 : 1 < r
  · have hdiff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) r) := by
      intro z hz
      have hd1 : DifferentiableAt ℂ (fun z : ℂ => y + z • (x - y)) z :=
        (differentiableAt_const _).add (differentiableAt_id.smul_const _)
      have hfAt : DifferentiableAt ℂ f (y + z • (x - y)) :=
        (hf _ (hline z hz)).differentiableAt (Metric.isOpen_ball.mem_nhds (hline z hz))
      exact (hfAt.comp z hd1).differentiableWithinAt
    have hmaps : MapsTo ψ (Metric.ball (0 : ℂ) r) (Metric.closedBall (ψ 0) (2 * M)) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h0 : y + (0 : ℂ) • (x - y) ∈ Metric.ball c R := hline 0 (Metric.mem_ball_self hrpos)
      calc
        ‖ψ z - ψ 0‖ ≤ ‖ψ z‖ + ‖ψ 0‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hM _ (hline z hz)) (hM _ h0)
        _ = 2 * M := by ring
    have h1mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]
      exact hr1
    have hS := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps h1mem
    rw [dist_zero_right, norm_one, mul_one] at hS
    have e1 : ψ 1 = f x := by simp [hψ]
    have e0 : ψ 0 = f y := by simp [hψ]
    rw [e1, e0, dist_eq_norm] at hS
    calc
      ‖f x - f y‖ ≤ 2 * M / r := hS
      _ = (4 * M / R) * ‖x - y‖ := by rw [hr]; field_simp; ring
  · rw [not_lt] at hr1
    have hbig : R / 2 ≤ ‖x - y‖ := by
      rw [hr, div_le_one hd] at hr1
      exact hr1
    have hxb : x ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
    have hyb : y ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
    calc
      ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hM x hxb) (hM y hyb)
      _ = (4 * M / R) * (R / 2) := by field_simp; ring
      _ ≤ (4 * M / R) * ‖x - y‖ := mul_le_mul_of_nonneg_left hbig (by positivity)

private def mixedComplexLayoutCLM (C : MixedCertificate K S) : ComplexSpace a →L[ℂ]
    ((ℂ × ℂ) × MixedCoefficientPoint S) :=
  ∑ j, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin a => ℂ) j).smulRight
    (mixedDirection (C.layout (Pi.single j 1)))

private def mixedCoefficientLayoutCLM (C : MixedCertificate K S) :
    ComplexSpace a →L[ℂ] (MixedCoefficientPoint S) :=
  (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (MixedCoefficientPoint S)).comp (mixedComplexLayoutCLM C)

private theorem mixedComplexLayoutCLM_apply (y : ComplexSpace a) :
    mixedComplexLayoutCLM C y = mixedComplexLayout C y := by
  simp [mixedComplexLayoutCLM, mixedComplexLayout,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]

private theorem mixedCoefficientLayoutCLM_apply (y : ComplexSpace a) :
    mixedCoefficientLayoutCLM C y = (mixedComplexLayout C y).2 := by
  change (mixedComplexLayoutCLM C y).2 = (mixedComplexLayout C y).2
  rw [mixedComplexLayoutCLM_apply]

private theorem mixedFactor_restrict_eq (X : MixedComparableChart G c₀ word A) (ν : ℝ) (P : ℕ) :
    mixedFactor X.data ν P = mixedFactor X.baseData ν P := by
  funext t w
  simp [mixedFactor, MixedComparableChart.data, MixedComparableChart.extension,
    MixedChartData.restrict, FlagChartExtension.restrict, FlagOrdinaryExtension.restrict]

private theorem mixed_scale_error_bound {L B C₀ W ε d : ℝ} (m : ℕ)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hC : 1 ≤ C₀) (hW : 1 ≤ W)
    (hLC : L + 1 ≤ C₀) (hBC : B ≤ C₀) (hε : 0 ≤ ε)
    (hd : d ≤ ε / (C₀ * W) ^ (m + 1)) :
    (L + 1) * d * (B * W) ^ m ≤ ε := by
  have hCpos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC
  have hWpos : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have hLplus : 0 ≤ L + 1 := by linarith
  have hbase : 0 < C₀ * W := mul_pos hCpos hWpos
  have hLdiv : (L + 1) / C₀ ≤ 1 := (div_le_one hCpos).2 hLC
  have hBdiv : B / C₀ ≤ 1 := (div_le_one hCpos).2 hBC
  have hBdiv0 : 0 ≤ B / C₀ := div_nonneg hB hCpos.le
  have hpow : (B / C₀) ^ m ≤ 1 := pow_le_one₀ hBdiv0 hBdiv
  have hWdiv : 1 / W ≤ 1 := (div_le_one hWpos).2 hW
  have hden : (C₀ * W) ^ (m + 1) ≠ 0 := (pow_pos hbase _).ne'
  have heq :
      (L + 1) * (ε / (C₀ * W) ^ (m + 1)) * (B * W) ^ m =
        ε * ((L + 1) / C₀) * (B / C₀) ^ m * (1 / W) := by
    rw [mul_pow, mul_pow, div_pow]
    field_simp [ne_of_gt hCpos, ne_of_gt hWpos,
      pow_ne_zero _ (ne_of_gt hCpos), pow_ne_zero _ (ne_of_gt hWpos)]
    ring
  calc
    (L + 1) * d * (B * W) ^ m ≤
        (L + 1) * (ε / (C₀ * W) ^ (m + 1)) * (B * W) ^ m := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd hLplus)
        (pow_nonneg (mul_nonneg hB (le_trans zero_le_one hW)) _)
    _ = ε * ((L + 1) / C₀) * (B / C₀) ^ m * (1 / W) := heq
    _ ≤ ε := by
      have hprod : ((L + 1) / C₀) * (B / C₀) ^ m * (1 / W) ≤ 1 := by
        calc
          ((L + 1) / C₀) * (B / C₀) ^ m * (1 / W) ≤ 1 * 1 * 1 := by
            gcongr
          _ = 1 := by ring
      calc
        ε * ((L + 1) / C₀) * (B / C₀) ^ m * (1 / W) =
            ε * (((L + 1) / C₀) * (B / C₀) ^ m * (1 / W)) := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hprod hε
        _ = ε := by ring

private theorem mixed_analyticOnNhd_factor (X : MixedComparableChart G c₀ word A)
    (ν : ℝ) (P : ℕ) (t : Fin (P + m + 2)) :
    AnalyticOnNhd ℂ (mixedFactor X.baseData ν P t) X.baseData.ordinaryDomain := by
  classical
  intro w hw
  have hE : w ∈ X.baseExtension.domain := hw.1.1.1
  have hclockDomain : w ∈ (X.baseData.clock 0).domain := hw.1.1.2
  have hclock : AnalyticAt ℂ (fun z => (X.baseData.clock 0).value z) w :=
    (X.baseData.clock 0).analytic w hclockDomain
  unfold mixedFactor
  by_cases htp : t.val ≤ P
  · simp only [if_pos htp]
    by_cases hν : ν = 0
    · simp only [if_pos hν]
      exact analyticAt_const
    · simp only [if_neg hν]
      have hbg : AnalyticAt ℂ (fun z => X.baseExtension.background z (mixedLeadNode A)) w :=
        X.baseExtension.background_analytic (mixedLeadNode A) w hE
      have harg : AnalyticAt ℂ
          (fun z => (t.val : ℂ) * X.baseExtension.background z (mixedLeadNode A) -
            (ν : ℂ) * (X.baseData.clock 0).value z) w :=
        (analyticAt_const.mul hbg).sub (analyticAt_const.mul hclock)
      exact analyticAt_cexp.comp harg
  · simp only [if_neg htp]
    by_cases ht : t.val = P + 1
    · simp only [if_pos ht]
      have hbg : AnalyticAt ℂ (fun z => X.baseExtension.background z (mixedLeadNode A)) w :=
        X.baseExtension.background_analytic (mixedLeadNode A) w hE
      exact (analyticAt_cexp.comp hbg.neg).div_const
    · simp only [if_neg ht]
      by_cases hratio : P + 2 ≤ t.val
      · simp only [dif_pos hratio]
        by_cases hused : MixedRatioUsed A ⟨t.val - (P + 2), by omega⟩
        · simp only [if_pos hused]
          have hbgRatio : AnalyticAt ℂ
              (fun z => X.baseExtension.background z ⟨t.val - (P + 2), by omega⟩) w :=
            X.baseExtension.background_analytic _ w hE
          have hbgLead : AnalyticAt ℂ
              (fun z => X.baseExtension.background z (mixedLeadNode A)) w :=
            X.baseExtension.background_analytic _ w hE
          exact analyticAt_cexp.comp (hbgRatio.sub hbgLead)
        · simp only [if_neg hused]
          exact analyticAt_cexp.comp (analyticAt_const.mul hclock)
      · simp only [dif_neg hratio]
        exact analyticAt_cexp.comp (analyticAt_const.mul hclock)

private theorem mixed_scaleStep_iterate_stable (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) :
    ∀ r : ℕ, ∀ i : Fin m, m - r ≤ i.val →
      (flagScaleStep F B X)^[r + 1] 0 i = (flagScaleStep F B X)^[r] 0 i := by
  intro r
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
      change flagScaleStep F B X (T^[r + 1] 0) i = flagScaleStep F B X (T^[r] 0) i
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
            have hval : i.val < q.val := by simpa only [Fin.lt_def] using hiq
            omega
          rw [ih q hq]

private theorem mixed_scaleVector_fixed (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) :
    flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
  have hstable : ∀ i : Fin m,
      (flagScaleStep F B X)^[m + 1] 0 i = (flagScaleStep F B X)^[m] 0 i := by
    intro i
    exact mixed_scaleStep_iterate_stable F B X m i (by omega)
  funext i
  simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable i

private theorem mixed_scaleVector_dependent (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) {i : Fin m}
    (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i =
      Complex.exp (∑ q, (F.coefficient i q : ℂ) * flagScaleVector F B X q + B i) := by
  have h := congrFun (mixed_scaleVector_fixed F B X) i
  change flagScaleStep F B X (flagScaleVector F B X) i = _ at h
  simp [flagScaleStep, hi] at h
  exact h.symm

private theorem mixed_scaleVector_free (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) {i : Fin m}
    (hi : i ∈ Set.range F.freeNode) :
    flagScaleVector F B X i = X (Classical.choose hi) := by
  have h := congrFun (mixed_scaleVector_fixed F B X) i
  change flagScaleStep F B X (flagScaleVector F B X) i = _ at h
  simp [flagScaleStep, hi] at h
  exact h.symm

private theorem mixed_scaleVector_perturb (F : FlagSignature m k) (j : Fin m)
    {B B' : ComplexSpace m} {X X' : ComplexSpace k} {W δ : ℝ}
    (hW : 1 ≤ W) (hδ : 0 ≤ δ)
    (hZ : ∀ i, j ≤ i → ‖flagScaleVector F B X i‖ ≤ W)
    (hB : ∀ i, ‖B' i - B i‖ ≤ δ)
    (hX : ∀ t, j ≤ F.freeNode t → ‖X' t - X t‖ ≤ δ)
    (hsmall : δ * (4 * (1 + ∑ i, ∑ q, |F.coefficient i q|) * W) ^ m ≤ 1) :
    ∀ i, j ≤ i →
      ‖flagScaleVector F B' X' i - flagScaleVector F B X i‖ ≤
        δ * (4 * (1 + ∑ i, ∑ q, |F.coefficient i q|) * W) ^ m := by
  classical
  let Sc : ℝ := ∑ i, ∑ q, |F.coefficient i q|
  let Q : ℝ := 4 * (1 + Sc) * W
  have hSc : 0 ≤ Sc := by positivity
  have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith [hW, hSc]
  have hQSc : 1 + Sc ≤ Q := by
    dsimp [Q]
    nlinarith [hW, hSc]
  have hfactor : 2 * W * (1 + Sc) ≤ Q := by
    dsimp [Q]
    nlinarith [hW, hSc]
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
            rw [mixed_scaleVector_free F B' X' hfree, mixed_scaleVector_free F B X hfree]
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
            have hrec : ∀ q : Fin m, i < q →
                ‖Z' q - Z q‖ ≤ δ * Q ^ (m - q.val) := by
              intro q hiq
              have htailq : m - r ≤ q.val := by
                have hval : i.val < q.val := by simpa only [Fin.lt_def] using hiq
                omega
              exact ih q htailq (le_trans hji (le_of_lt hiq))
            have hdep' := mixed_scaleVector_dependent F B' X' hfree
            have hdep := mixed_scaleVector_dependent F B X hfree
            let U' : ℂ := ∑ q, (F.coefficient i q : ℂ) * Z' q + B' i
            let U : ℂ := ∑ q, (F.coefficient i q : ℂ) * Z q + B i
            let Δ : ℂ := U' - U
            have hU' : Z' i = Complex.exp U' := by simpa [Z', U'] using hdep'
            have hU : Z i = Complex.exp U := by simpa [Z, U] using hdep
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
                ‖∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)‖ ≤ Sc * (δ * Q ^ d) := by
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
                        _ ≤ |F.coefficient i q| * (δ * Q ^ d) := by gcongr
                    · have hqi : q ≤ i := le_of_not_gt hiq
                      have hzero := F.triangular i q hqi
                      simp [hzero]
                _ = (∑ q, |F.coefficient i q|) * (δ * Q ^ d) := by rw [← Finset.sum_mul]
                _ ≤ Sc * (δ * Q ^ d) := mul_le_mul_of_nonneg_right hrowSum (by positivity)
            have hQpow : 1 ≤ Q ^ d := one_le_pow₀ hQ
            have hDeltabound : ‖Δ‖ ≤ (1 + Sc) * (δ * Q ^ d) := by
              rw [hΔeq]
              calc
                ‖(∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)) + (B' i - B i)‖ ≤
                    ‖∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)‖ + ‖B' i - B i‖ := norm_add_le _ _
                _ ≤ Sc * (δ * Q ^ d) + δ := add_le_add hDeltaSum (hB i)
                _ ≤ (1 + Sc) * (δ * Q ^ d) := by nlinarith [hδ, hSc, hQpow]
            have hdle : d + 1 ≤ m := by dsimp [d]; omega
            have hDeltaLeOne : ‖Δ‖ ≤ 1 := by
              calc
                ‖Δ‖ ≤ (1 + Sc) * (δ * Q ^ d) := hDeltabound
                _ ≤ Q * (δ * Q ^ d) := mul_le_mul_of_nonneg_right hQSc (by positivity)
                _ = δ * Q ^ (d + 1) := by rw [pow_succ]; ring
                _ ≤ δ * Q ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ hdle) hδ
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
              _ ≤ W * (2 * ‖Δ‖) := mul_le_mul hZi hnormExp (norm_nonneg _) (by positivity)
              _ ≤ W * (2 * ((1 + Sc) * (δ * Q ^ d))) := by gcongr
              _ = (2 * W * (1 + Sc)) * (δ * Q ^ d) := by ring
              _ ≤ Q * (δ * Q ^ d) := mul_le_mul_of_nonneg_right hfactor (by positivity)
              _ = δ * Q ^ (d + 1) := by rw [pow_succ]; ring
              _ = δ * Q ^ (m - i.val) := by rw [hd]
  intro i hji
  have h := hstep m i (by omega) hji
  have hpow : m - i.val ≤ m := by omega
  calc
    ‖flagScaleVector F B' X' i - flagScaleVector F B X i‖ ≤ δ * Q ^ (m - i.val) := h
    _ ≤ δ * Q ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ hpow) hδ

/- Proof sketch. As `layerLatePoint_motion` (OneRateLayers/Pending/LatePointMotion.lean) with `ρ := X.radius` and
`ball (complexify b) (4ρ) ⊆ X.baseData.ordinaryDomain` (`X.ball_inside`; `fun i => (b i : ℂ)` is `complexify b`; the
restricted `X.data`, `X.extension` have the same values and backgrounds). The
backgrounds `X.extension.background · l` (analytic on `X.extension.domain ⊇ X.data.ordinaryDomain`), both clock values
`(X.data.clock i).value`, the bounded data `(X.data.bounded i).value` and the factors `mixedFactor X.data ν P t`
(`analyticOnNhd_mixedFactor`) are analytic on the `4ρ` ball, so their derivatives are bounded on the compact
`closedBall (complexify b) (3ρ)` and they are `L`-Lipschitz on the convex ball of radius `2ρ` (`Convex.norm_image_sub_le_of_norm_fderiv_le`); the coefficient point `(X.data.point x).2` is the fixed
linear map `mixedComplexLayout C` of the bounded data. The ordinary and free parts move by at most `‖x - x₀‖`. With
`Sc := ∑ i, ∑ l, |F.coefficient i l|` and `C₀ := max 1 (max (L + 1) (4 * (1 + Sc) * (L + 1)) + 2 / ρ + 1)`, from
`‖x - x₀‖ < ε / (C₀ W)^(m+1) ≤ ρ / 2` the ordinary part lies in the ball of radius `3/2 ρ`, the data move by
`≤ L ‖x - x₀‖ ≤ ε`, and `flagScaleVector_perturb` with `δ := (L + 1) ‖x - x₀‖` bounds the motion of the scales from
node `j` on by `δ (4 (1 + Sc) W)^m ≤ ε`. -/
/-- On complex balls of radius `ε (C₀ W)^{-(m+1)}` about a point whose ordinary part lies in the chart ball and whose
scales from node `j` on are bounded by `W`, the ordinary part stays in the base chart data and the inner chart ball and the coefficient point,
both clock values, the scales from node `j` on and the factors of a charge presentation move by at most `ε`. -/
theorem mixedLatePoint_motion (X : MixedComparableChart G c₀ word A) (ν : ℝ) (P : ℕ) :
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
        (∀ l, j ≤ l → ‖flagScales X.extension x l - flagScales X.extension x₀ l‖ ≤ ε) ∧
        ∀ t, ‖mixedFactor X.data ν P t (complexOrdinaryPart x) -
          mixedFactor X.data ν P t (complexOrdinaryPart x₀)‖ ≤ ε := by
  classical
  let c : ComplexSpace n := fun i => (b i : ℂ)
  have hwideRadius : 2 * (2 * X.radius) = 4 * X.radius := by ring
  have hwideData : Metric.ball c (2 * (2 * X.radius)) ⊆ X.baseData.ordinaryDomain := by
    rw [hwideRadius]
    exact X.ball_inside
  have hwideExtension : Metric.ball c (2 * (2 * X.radius)) ⊆ X.baseExtension.domain := by
    intro w hw
    have h := hwideData hw
    exact h.1.1.1
  have hwideClock : ∀ i : Fin 2,
      Metric.ball c (2 * (2 * X.radius)) ⊆ (X.baseData.clock i).domain := by
    intro i w hw
    have h := hwideData hw
    fin_cases i
    · exact h.1.1.2
    · exact h.1.2
  have hwideBounded : ∀ i : Fin a,
      Metric.ball c (2 * (2 * X.radius)) ⊆ (X.baseData.bounded i).domain := by
    intro i w hw
    exact Set.mem_iInter.mp (hwideData hw).2 i
  have hsub3 : Metric.ball c (3 * X.radius) ⊆
      Metric.ball c (3 / 2 * (2 * X.radius)) := by
    apply Metric.ball_subset_ball
    nlinarith [X.radius_pos]
  have hbg_exists : ∀ l : Fin m, ∃ M : ℝ, ∀ w ∈ Metric.ball c (3 / 2 * (2 * X.radius)),
      ‖X.baseExtension.background w l‖ ≤ M := by
    intro l
    exact exists_bound_of_ball_inside (X.baseExtension.background_analytic l)
      (mul_pos (by norm_num) X.radius_pos) hwideExtension
  have hclock_exists : ∀ i : Fin 2, ∃ M : ℝ, ∀ w ∈ Metric.ball c (3 / 2 * (2 * X.radius)),
      ‖(X.baseData.clock i).value w‖ ≤ M := by
    intro i
    exact exists_bound_of_ball_inside (X.baseData.clock i).analytic
      (mul_pos (by norm_num) X.radius_pos) (hwideClock i)
  have hbounded_exists : ∀ i : Fin a, ∃ M : ℝ, ∀ w ∈ Metric.ball c (3 / 2 * (2 * X.radius)),
      ‖(X.baseData.bounded i).value w‖ ≤ M := by
    intro i
    exact exists_bound_of_ball_inside (X.baseData.bounded i).analytic
      (mul_pos (by norm_num) X.radius_pos) (hwideBounded i)
  have hfactor_exists : ∀ t : Fin (P + m + 2), ∃ M : ℝ,
      ∀ w ∈ Metric.ball c (3 / 2 * (2 * X.radius)),
        ‖mixedFactor X.baseData ν P t w‖ ≤ M := by
    intro t
    exact exists_bound_of_ball_inside (mixed_analyticOnNhd_factor X ν P t)
      (mul_pos (by norm_num) X.radius_pos) hwideData
  choose Mbg hMbg using hbg_exists
  choose Mclock hMclock using hclock_exists
  choose Mbounded hMbounded using hbounded_exists
  choose Mfactor hMfactor using hfactor_exists
  let Bbg : ℝ := ∑ l : Fin m, |Mbg l|
  let Bclock : ℝ := ∑ i : Fin 2, |Mclock i|
  let Bbounded : ℝ := ∑ i : Fin a, |Mbounded i|
  let Bfactor : ℝ := ∑ t : Fin (P + m + 2), |Mfactor t|
  have hBbg : ∀ w ∈ Metric.ball c (3 * X.radius), ∀ l,
      ‖X.baseExtension.background w l‖ ≤ Bbg := by
    intro w hw l
    calc
      ‖X.baseExtension.background w l‖ ≤ |Mbg l| :=
        (hMbg l w (hsub3 hw)).trans (le_abs_self _)
      _ ≤ Bbg := Finset.single_le_sum (f := fun i : Fin m => |Mbg i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ l)
  have hBclock : ∀ w ∈ Metric.ball c (3 * X.radius), ∀ i,
      ‖(X.baseData.clock i).value w‖ ≤ Bclock := by
    intro w hw i
    calc
      ‖(X.baseData.clock i).value w‖ ≤ |Mclock i| :=
        (hMclock i w (hsub3 hw)).trans (le_abs_self _)
      _ ≤ Bclock := Finset.single_le_sum (f := fun q : Fin 2 => |Mclock q|)
        (fun q _ => abs_nonneg _) (Finset.mem_univ i)
  have hBbounded : ∀ w ∈ Metric.ball c (3 * X.radius), ∀ i,
      ‖(X.baseData.bounded i).value w‖ ≤ Bbounded := by
    intro w hw i
    calc
      ‖(X.baseData.bounded i).value w‖ ≤ |Mbounded i| :=
        (hMbounded i w (hsub3 hw)).trans (le_abs_self _)
      _ ≤ Bbounded := Finset.single_le_sum (f := fun q : Fin a => |Mbounded q|)
        (fun q _ => abs_nonneg _) (Finset.mem_univ i)
  have hBfactor : ∀ w ∈ Metric.ball c (3 * X.radius), ∀ t,
      ‖mixedFactor X.baseData ν P t w‖ ≤ Bfactor := by
    intro w hw t
    calc
      ‖mixedFactor X.baseData ν P t w‖ ≤ |Mfactor t| :=
        (hMfactor t w (hsub3 hw)).trans (le_abs_self _)
      _ ≤ Bfactor := Finset.single_le_sum (f := fun q : Fin (P + m + 2) => |Mfactor q|)
        (fun q _ => abs_nonneg _) (Finset.mem_univ t)
  have h3in4 : Metric.ball c (3 * X.radius) ⊆ Metric.ball c (4 * X.radius) :=
    Metric.ball_subset_ball (by nlinarith [X.radius_pos])
  have h3data : Metric.ball c (3 * X.radius) ⊆ X.baseData.ordinaryDomain :=
    h3in4.trans X.ball_inside
  have h3extension : Metric.ball c (3 * X.radius) ⊆ X.baseExtension.domain := by
    intro w hw
    exact (h3data hw).1.1.1
  have h3clock : ∀ i : Fin 2, Metric.ball c (3 * X.radius) ⊆ (X.baseData.clock i).domain := by
    intro i w hw
    have h := h3data hw
    fin_cases i
    · exact h.1.1.2
    · exact h.1.2
  have h3bounded : ∀ i : Fin a, Metric.ball c (3 * X.radius) ⊆ (X.baseData.bounded i).domain := by
    intro i w hw
    exact Set.mem_iInter.mp (h3data hw).2 i
  have hρ3 : 0 < 3 * X.radius := mul_pos (by norm_num) X.radius_pos
  have hbgDiff : ∀ l, DifferentiableOn ℂ (fun w => X.baseExtension.background w l)
      (Metric.ball c (3 * X.radius)) := by
    intro l w hw
    exact (X.baseExtension.background_analytic l w (h3extension hw)).differentiableAt.differentiableWithinAt
  have hclockDiff : ∀ i, DifferentiableOn ℂ (fun w => (X.baseData.clock i).value w)
      (Metric.ball c (3 * X.radius)) := by
    intro i w hw
    exact ((X.baseData.clock i).analytic w (h3clock i hw)).differentiableAt.differentiableWithinAt
  have hboundedDiff : ∀ i, DifferentiableOn ℂ (fun w => (X.baseData.bounded i).value w)
      (Metric.ball c (3 * X.radius)) := by
    intro i w hw
    exact ((X.baseData.bounded i).analytic w (h3bounded i hw)).differentiableAt.differentiableWithinAt
  have hfactorDiff : ∀ t, DifferentiableOn ℂ (fun w => mixedFactor X.baseData ν P t w)
      (Metric.ball c (3 * X.radius)) := by
    intro t w hw
    exact (mixed_analyticOnNhd_factor X ν P t w (h3data hw)).differentiableAt.differentiableWithinAt
  let Lbg : ℝ := 4 * Bbg / (3 * X.radius)
  let Lclock : ℝ := 4 * Bclock / (3 * X.radius)
  let Lbounded : ℝ := 4 * Bbounded / (3 * X.radius)
  let Lfactor : ℝ := 4 * Bfactor / (3 * X.radius)
  let Lpoint : ℝ := ‖mixedCoefficientLayoutCLM (C := C)‖ * Lbounded
  have hLbg0 : 0 ≤ Lbg := by dsimp [Lbg]; positivity
  have hLclock0 : 0 ≤ Lclock := by dsimp [Lclock]; positivity
  have hLbounded0 : 0 ≤ Lbounded := by dsimp [Lbounded]; positivity
  have hLfactor0 : 0 ≤ Lfactor := by dsimp [Lfactor]; positivity
  have hLpoint0 : 0 ≤ Lpoint := by dsimp [Lpoint]; positivity
  have hbgLip {w z : ComplexSpace n} (hw : w ∈ Metric.closedBall c (3 / 2 * X.radius))
      (hz : z ∈ Metric.closedBall c (3 / 2 * X.radius)) (l : Fin m) :
      ‖X.baseExtension.background w l - X.baseExtension.background z l‖ ≤ Lbg * ‖w - z‖ := by
    have hw' : w ∈ Metric.closedBall c (3 * X.radius / 2) := by
      simpa only [show 3 * X.radius / 2 = 3 / 2 * X.radius by ring] using hw
    have hz' : z ∈ Metric.closedBall c (3 * X.radius / 2) := by
      simpa only [show 3 * X.radius / 2 = 3 / 2 * X.radius by ring] using hz
    simpa [Lbg] using mixed_lipschitz_of_bounded_ball hρ3 (hbgDiff l)
      (fun w hw => hBbg w hw l) hw' hz'
  have hclockLip {w z : ComplexSpace n} (hw : w ∈ Metric.closedBall c (3 / 2 * X.radius))
      (hz : z ∈ Metric.closedBall c (3 / 2 * X.radius)) (i : Fin 2) :
      ‖(X.baseData.clock i).value w - (X.baseData.clock i).value z‖ ≤ Lclock * ‖w - z‖ := by
    have hw' : w ∈ Metric.closedBall c (3 * X.radius / 2) := by
      simpa only [show 3 * X.radius / 2 = 3 / 2 * X.radius by ring] using hw
    have hz' : z ∈ Metric.closedBall c (3 * X.radius / 2) := by
      simpa only [show 3 * X.radius / 2 = 3 / 2 * X.radius by ring] using hz
    simpa [Lclock] using mixed_lipschitz_of_bounded_ball hρ3 (hclockDiff i)
      (fun w hw => hBclock w hw i) hw' hz'
  have hboundedLip {w z : ComplexSpace n} (hw : w ∈ Metric.closedBall c (3 / 2 * X.radius))
      (hz : z ∈ Metric.closedBall c (3 / 2 * X.radius)) (i : Fin a) :
      ‖(X.baseData.bounded i).value w - (X.baseData.bounded i).value z‖ ≤ Lbounded * ‖w - z‖ := by
    have hw' : w ∈ Metric.closedBall c (3 * X.radius / 2) := by
      simpa only [show 3 * X.radius / 2 = 3 / 2 * X.radius by ring] using hw
    have hz' : z ∈ Metric.closedBall c (3 * X.radius / 2) := by
      simpa only [show 3 * X.radius / 2 = 3 / 2 * X.radius by ring] using hz
    simpa [Lbounded] using mixed_lipschitz_of_bounded_ball hρ3 (hboundedDiff i)
      (fun w hw => hBbounded w hw i) hw' hz'
  have hfactorLip {w z : ComplexSpace n} (hw : w ∈ Metric.closedBall c (3 / 2 * X.radius))
      (hz : z ∈ Metric.closedBall c (3 / 2 * X.radius)) (t : Fin (P + m + 2)) :
      ‖mixedFactor X.baseData ν P t w - mixedFactor X.baseData ν P t z‖ ≤ Lfactor * ‖w - z‖ := by
    have hw' : w ∈ Metric.closedBall c (3 * X.radius / 2) := by
      simpa only [show 3 * X.radius / 2 = 3 / 2 * X.radius by ring] using hw
    have hz' : z ∈ Metric.closedBall c (3 * X.radius / 2) := by
      simpa only [show 3 * X.radius / 2 = 3 / 2 * X.radius by ring] using hz
    simpa [Lfactor] using mixed_lipschitz_of_bounded_ball hρ3 (hfactorDiff t)
      (fun w hw => hBfactor w hw t) hw' hz'
  let Sc : ℝ := ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|
  let Bscale : ℝ := 4 * (1 + Sc)
  let C₀ : ℝ :=
    max 1 <| max (2 / X.radius) <| max (Lbg + 1) <| max Bscale <|
      max Lclock <| max Lbounded <| max Lpoint Lfactor
  have hC₀one : 1 ≤ C₀ := le_max_left _ _
  have hC₀radius : 2 / X.radius ≤ C₀ := by
    dsimp [C₀]
    simp only [le_max_iff]
    exact Or.inr (Or.inl le_rfl)
  have hC₀scale : Lbg + 1 ≤ C₀ := by
    dsimp [C₀]
    simp only [le_max_iff]
    exact Or.inr (Or.inr (Or.inl le_rfl))
  have hC₀Bscale : Bscale ≤ C₀ := by
    dsimp [C₀]
    simp only [le_max_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inl le_rfl)))
  have hC₀clock : Lclock ≤ C₀ := by
    dsimp [C₀]
    simp only [le_max_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl le_rfl))))
  have hC₀bounded : Lbounded ≤ C₀ := by
    dsimp [C₀]
    simp only [le_max_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl le_rfl)))))
  have hC₀point : Lpoint ≤ C₀ := by
    dsimp [C₀]
    simp only [le_max_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl le_rfl))))))
  have hC₀factor : Lfactor ≤ C₀ := by
    dsimp [C₀]
    simp only [le_max_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr le_rfl))))))
  have hSc : 0 ≤ Sc := by
    dsimp [Sc]
    positivity
  have hBscale0 : 0 ≤ Bscale := by dsimp [Bscale]; positivity
  refine ⟨C₀, hC₀one, ?_⟩
  intro j W ε hW hε hε1 x₀ x hx₀ hsc₀ hdist
  let w₀ := complexOrdinaryPart x₀
  let w := complexOrdinaryPart x
  let d := ‖x - x₀‖
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀one
  have hWpos : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have hbase1 : 1 ≤ C₀ * W := one_le_mul_of_one_le_of_one_le hC₀one hW
  have hpow1 : 1 ≤ (C₀ * W) ^ m := one_le_pow₀ hbase1
  have hdenbase : C₀ ≤ C₀ * W := by
    calc
      C₀ = C₀ * 1 := by ring
      _ ≤ C₀ * W := mul_le_mul_of_nonneg_left hW (by positivity)
  have hdenpow : C₀ * W ≤ (C₀ * W) ^ (m + 1) := by
    rw [pow_succ]
    calc
      C₀ * W = 1 * (C₀ * W) := by ring
      _ ≤ (C₀ * W) ^ m * (C₀ * W) :=
        mul_le_mul_of_nonneg_right hpow1 (by positivity)
  have hC₀den : C₀ ≤ (C₀ * W) ^ (m + 1) := hdenbase.trans hdenpow
  have hdsmall : d < X.radius / 2 := by
    calc
      d < ε / (C₀ * W) ^ (m + 1) := hdist
      _ ≤ 1 / (C₀ * W) ^ (m + 1) :=
        div_le_div_of_nonneg_right hε1 (pow_pos (mul_pos hC₀pos hWpos) _).le
      _ ≤ 1 / C₀ := div_le_div_of_nonneg_left (by norm_num) hC₀pos hC₀den
      _ ≤ X.radius / 2 := by
        rw [div_le_iff₀ hC₀pos]
        have hC₀r : 2 ≤ C₀ * X.radius := (div_le_iff₀ X.radius_pos).mp hC₀radius
        nlinarith
  have hd0 : 0 ≤ d := norm_nonneg _
  have hdbyC₀ : d ≤ ε / C₀ := by
    calc
      d ≤ ε / (C₀ * W) ^ (m + 1) := le_of_lt hdist
      _ ≤ ε / C₀ := div_le_div_of_nonneg_left hε.le hC₀pos hC₀den
  have hLdist (L : ℝ) (hL : L ≤ C₀) : L * d ≤ ε := by
    calc
      L * d ≤ C₀ * d := mul_le_mul_of_nonneg_right hL hd0
      _ ≤ C₀ * (ε / C₀) := mul_le_mul_of_nonneg_left hdbyC₀ hC₀pos.le
      _ = ε := by field_simp [ne_of_gt hC₀pos]
  have hOrdMove : ‖w - w₀‖ ≤ d := by
    apply (pi_norm_le_iff_of_nonneg hd0).2
    intro i
    simpa [w, w₀, complexOrdinaryPart] using
      (norm_le_pi_norm (x - x₀) (Fin.castAdd k i))
  have hw₀ball : w₀ ∈ Metric.ball c X.radius := by
    simpa [w₀, c] using hx₀
  have hwball : w ∈ Metric.ball c (3 / 2 * X.radius) := by
    apply Metric.mem_ball.mpr
    have htri := dist_triangle w w₀ c
    have hw₀' : dist w₀ c < X.radius := Metric.mem_ball.mp hw₀ball
    have hmove : dist w w₀ ≤ d := by simpa [dist_eq_norm] using hOrdMove
    have hd' : d < X.radius / 2 := hdsmall
    nlinarith
  have hwdomain : w ∈ X.baseData.ordinaryDomain := by
    have hw' : dist w c < 3 / 2 * X.radius := Metric.mem_ball.mp hwball
    have hrad : 3 / 2 * X.radius < 4 * X.radius := by nlinarith [X.radius_pos]
    exact X.ball_inside (Metric.mem_ball.mpr (lt_trans hw' hrad))
  have hw₀closed : w₀ ∈ Metric.closedBall c (3 / 2 * X.radius) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by nlinarith [X.radius_pos]) hw₀ball)
  have hwclosed : w ∈ Metric.closedBall c (3 / 2 * X.radius) :=
    Metric.ball_subset_closedBall hwball
  have hclockMove : ∀ i : Fin 2,
      ‖(X.data.clock i).value w - (X.data.clock i).value w₀‖ ≤ ε := by
    intro i
    have hbase := hclockLip hwclosed hw₀closed i
    have hbase' : ‖(X.data.clock i).value w - (X.data.clock i).value w₀‖ ≤
        Lclock * ‖w - w₀‖ := by
      simpa [MixedComparableChart.data, MixedComparableChart.extension,
        MixedChartData.restrict, FlagChartExtension.restrict, FlagOrdinaryExtension.restrict] using hbase
    exact (hbase'.trans (mul_le_mul_of_nonneg_left hOrdMove hLclock0)).trans (hLdist Lclock hC₀clock)
  have hboundedVals : ‖fun i : Fin a => (X.baseData.bounded i).value w -
      (X.baseData.bounded i).value w₀‖ ≤ Lbounded * ‖w - w₀‖ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hLbounded0 (norm_nonneg _))).2
    intro i
    exact hboundedLip hwclosed hw₀closed i
  have hpointBase :
      ‖(mixedComplexLayout C (fun i => (X.baseData.bounded i).value w)).2 -
        (mixedComplexLayout C (fun i => (X.baseData.bounded i).value w₀)).2‖ ≤
          Lpoint * ‖w - w₀‖ := by
    let u : ComplexSpace a := fun i => (X.baseData.bounded i).value w
    let v : ComplexSpace a := fun i => (X.baseData.bounded i).value w₀
    have hvec : (fun i => (X.baseData.bounded i).value w -
        (X.baseData.bounded i).value w₀) = u - v := by
      funext i
      rfl
    have hmap : mixedCoefficientLayoutCLM C
        (fun i => (X.baseData.bounded i).value w - (X.baseData.bounded i).value w₀) =
        (mixedComplexLayout C (fun i => (X.baseData.bounded i).value w)).2 -
          (mixedComplexLayout C (fun i => (X.baseData.bounded i).value w₀)).2 := by
      rw [hvec, map_sub, mixedCoefficientLayoutCLM_apply, mixedCoefficientLayoutCLM_apply]
    calc
      _ = ‖mixedCoefficientLayoutCLM (C := C)
          (fun i => (X.baseData.bounded i).value w - (X.baseData.bounded i).value w₀)‖ := by
            rw [hmap]
      _ ≤ ‖mixedCoefficientLayoutCLM (C := C)‖ *
          ‖fun i : Fin a => (X.baseData.bounded i).value w - (X.baseData.bounded i).value w₀‖ :=
            (mixedCoefficientLayoutCLM (C := C)).le_opNorm _
      _ ≤ ‖mixedCoefficientLayoutCLM (C := C)‖ * (Lbounded * ‖w - w₀‖) :=
            mul_le_mul_of_nonneg_left hboundedVals (norm_nonneg _)
      _ = Lpoint * ‖w - w₀‖ := by dsimp [Lpoint]; ring
  have hpointMove : ‖(X.data.point x).2 - (X.data.point x₀).2‖ ≤ ε := by
    have hbase : ‖(X.data.point x).2 - (X.data.point x₀).2‖ ≤ Lpoint * ‖w - w₀‖ := by
      simpa [MixedChartData.point, MixedComparableChart.data, MixedComparableChart.extension,
        MixedChartData.restrict, FlagChartExtension.restrict, FlagOrdinaryExtension.restrict] using hpointBase
    exact (hbase.trans (mul_le_mul_of_nonneg_left hOrdMove hLpoint0)).trans
      (hLdist Lpoint hC₀point)
  have hfactorMove : ∀ t : Fin (P + m + 2),
      ‖mixedFactor X.data ν P t w - mixedFactor X.data ν P t w₀‖ ≤ ε := by
    intro t
    have hbase := hfactorLip hwclosed hw₀closed t
    have hbase' : ‖mixedFactor X.data ν P t w - mixedFactor X.data ν P t w₀‖ ≤
        Lfactor * ‖w - w₀‖ := by
      simpa only [mixedFactor_restrict_eq] using hbase
    exact (hbase'.trans (mul_le_mul_of_nonneg_left hOrdMove hLfactor0)).trans
      (hLdist Lfactor hC₀factor)
  let δ : ℝ := (Lbg + 1) * d
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hBgMove : ∀ l : Fin m,
      ‖X.extension.background w l - X.extension.background w₀ l‖ ≤ δ := by
    intro l
    have hbase := hbgLip hwclosed hw₀closed l
    have hbase' : ‖X.extension.background w l - X.extension.background w₀ l‖ ≤
        Lbg * ‖w - w₀‖ := by
      simpa [MixedComparableChart.extension, FlagChartExtension.restrict] using hbase
    calc
      ‖X.extension.background w l - X.extension.background w₀ l‖ ≤ Lbg * d :=
        hbase'.trans (mul_le_mul_of_nonneg_left hOrdMove hLbg0)
      _ ≤ δ := by dsimp [δ]; gcongr <;> linarith [hLbg0]
  have hfreeMove : ∀ l : Fin k, ‖complexFreePart x l - complexFreePart x₀ l‖ ≤ δ := by
    intro l
    have hcoord : ‖complexFreePart x l - complexFreePart x₀ l‖ ≤ d := by
      simpa [complexFreePart] using norm_le_pi_norm (x - x₀) (Fin.natAdd n l)
    calc
      ‖complexFreePart x l - complexFreePart x₀ l‖ ≤ d := hcoord
      _ ≤ δ := by dsimp [δ]; nlinarith [hLbg0, hd0]
  have hδQ : δ * (4 * (1 + Sc) * W) ^ m ≤ ε := by
    dsimp [δ, Sc, Bscale]
    exact mixed_scale_error_bound m hLbg0 (by positivity) hC₀one hW hC₀scale hC₀Bscale
      hε.le (le_of_lt hdist)
  have hZ : ∀ l, j ≤ l → ‖flagScales X.extension x₀ l‖ ≤ W := hsc₀
  have hfreeMove' : ∀ l, j ≤ F.freeNode l →
      ‖complexFreePart x l - complexFreePart x₀ l‖ ≤ δ := by
    intro l _
    exact hfreeMove l
  have hδsmall : δ * (4 * (1 + ∑ i, ∑ l, |F.coefficient i l|) * W) ^ m ≤ 1 := by
    simpa [Sc] using hδQ.trans hε1
  have hscale := mixed_scaleVector_perturb F j hW hδ0 hZ hBgMove hfreeMove' hδsmall
  have hscaleMove : ∀ l, j ≤ l →
      ‖flagScales X.extension x l - flagScales X.extension x₀ l‖ ≤ ε := by
    intro l hl
    have h := hscale l hl
    calc
      ‖flagScales X.extension x l - flagScales X.extension x₀ l‖ ≤
          δ * (4 * (1 + Sc) * W) ^ m := by
        simpa only [flagScales] using h
      _ ≤ ε := hδQ
  refine ⟨hwdomain, hwball, hpointMove, ?_, hscaleMove, hfactorMove⟩
  intro i
  exact hclockMove i

end Hilbert16.MixedLayers
