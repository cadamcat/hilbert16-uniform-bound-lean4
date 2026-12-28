import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.SeparatedFieldsArrayBefore
import Hilbert16.MixedLayers.Pending.SeparatedFieldsBoxRoomOpenMem
import Hilbert16.MixedLayers.Pending.SeparatedFieldsCentralCover
import Hilbert16.MixedLayers.Pending.SeparatedFieldsChargeSlot
import Hilbert16.MixedLayers.Pending.SeparatedFieldsExponentBefore
import Hilbert16.MixedLayers.Pending.SeparatedFieldsExtractSmall
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLaterBound
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeadChild
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf
import Hilbert16.MixedLayers.Pending.SeparatedFieldsMonoidFinite
import Hilbert16.MixedLayers.Pending.SeparatedFieldsValueZero
import Hilbert16.MixedLayers.Pending.SeparatedFlagFactsAnalyticOnNhdMixedSepFactor
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.MatchesFinite
/-!
# Separated charge extractions after the leading node on small balls

Source: `08-mixed.tex:468–517,1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem sep_lipschitz_of_bounded_ball {E : Type*} [NormedAddCommGroup E]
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

private def sepComplexLayoutCLM (C : MixedCertificate K S) : ComplexSpace a →L[ℂ]
    ((ℂ × ℂ) × MixedCoefficientPoint S) :=
  ∑ j, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin a => ℂ) j).smulRight
    (mixedDirection (C.layout (Pi.single j 1)))

private def sepCoefficientLayoutCLM (C : MixedCertificate K S) :
    ComplexSpace a →L[ℂ] (MixedCoefficientPoint S) :=
  (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (MixedCoefficientPoint S)).comp (sepComplexLayoutCLM C)

private theorem sepComplexLayoutCLM_apply (y : ComplexSpace a) :
    sepComplexLayoutCLM C y = mixedComplexLayout C y := by
  simp [sepComplexLayoutCLM, mixedComplexLayout,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]

private theorem sepCoefficientLayoutCLM_apply (y : ComplexSpace a) :
    sepCoefficientLayoutCLM C y = (mixedComplexLayout C y).2 := by
  change (sepComplexLayoutCLM C y).2 = (mixedComplexLayout C y).2
  rw [sepComplexLayoutCLM_apply]

private theorem sep_scale_error_bound {L B C₀ W ε d : ℝ} (m : ℕ)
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

private theorem sep_scaleStep_iterate_stable (F : FlagSignature m k)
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

private theorem sep_scaleVector_fixed (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) :
    flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
  have hstable : ∀ i : Fin m,
      (flagScaleStep F B X)^[m + 1] 0 i = (flagScaleStep F B X)^[m] 0 i := by
    intro i
    exact sep_scaleStep_iterate_stable F B X m i (by omega)
  funext i
  simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable i

private theorem sep_scaleVector_dependent (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) {i : Fin m}
    (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i =
      Complex.exp (∑ q, (F.coefficient i q : ℂ) * flagScaleVector F B X q + B i) := by
  have h := congrFun (sep_scaleVector_fixed F B X) i
  change flagScaleStep F B X (flagScaleVector F B X) i = _ at h
  simp [flagScaleStep, hi] at h
  exact h.symm

private theorem sep_scaleVector_free (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) {i : Fin m}
    (hi : i ∈ Set.range F.freeNode) :
    flagScaleVector F B X i = X (Classical.choose hi) := by
  have h := congrFun (sep_scaleVector_fixed F B X) i
  change flagScaleStep F B X (flagScaleVector F B X) i = _ at h
  simp [flagScaleStep, hi] at h
  exact h.symm

private theorem sep_scaleVector_perturb (F : FlagSignature m k) (j : Fin m)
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
            rw [sep_scaleVector_free F B' X' hfree, sep_scaleVector_free F B X hfree]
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
            have hdep' := sep_scaleVector_dependent F B' X' hfree
            have hdep := sep_scaleVector_dependent F B X hfree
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

/-- A point near a point of a coefficient box lies in the box enlarged by the distance. -/
private theorem sep_mixedCoefficientBox_of_near {am ir pr d : ℝ} {x y : MixedCoefficientPoint S}
    (hx : x ∈ mixedCoefficientBox S am ir pr) (hd : ‖y - x‖ ≤ d) :
    y ∈ mixedCoefficientBox S (am + d) (ir + d) (pr + d) := by
  have h1 : ‖y.1 - x.1‖ ≤ d := (norm_fst_le (y - x)).trans hd
  have h2 : ‖y.2.1 - x.2.1‖ ≤ d :=
    ((norm_fst_le (y - x).2).trans (norm_snd_le (y - x))).trans hd
  have h3 : ‖y.2.2.1 - x.2.2.1‖ ≤ d :=
    (((norm_fst_le (y - x).2.2).trans (norm_snd_le (y - x).2)).trans (norm_snd_le (y - x))).trans hd
  have h4 : ‖y.2.2.2 - x.2.2.2‖ ≤ d :=
    (((norm_snd_le (y - x).2.2).trans (norm_snd_le (y - x).2)).trans (norm_snd_le (y - x))).trans hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc ‖y.1‖ = ‖(y.1 - x.1) + x.1‖ := by rw [sub_add_cancel]
      _ ≤ ‖y.1 - x.1‖ + ‖x.1‖ := norm_add_le _ _
      _ < am + d := by linarith [hx.1]
  · calc ‖y.2.1‖ = ‖(y.2.1 - x.2.1) + x.2.1‖ := by rw [sub_add_cancel]
      _ ≤ ‖y.2.1 - x.2.1‖ + ‖x.2.1‖ := norm_add_le _ _
      _ < am + d := by linarith [hx.2.1]
  · calc ‖y.2.2.1 - (S.stateCenter : ℂ)‖ = ‖(y.2.2.1 - x.2.2.1) + (x.2.2.1 - (S.stateCenter : ℂ))‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖y.2.2.1 - x.2.2.1‖ + ‖x.2.2.1 - (S.stateCenter : ℂ)‖ := norm_add_le _ _
      _ < ir + d := by linarith [hx.2.2.1]
  · calc ‖y.2.2.2 - complexify S.parameterCenter‖ =
          ‖(y.2.2.2 - x.2.2.2) + (x.2.2.2 - complexify S.parameterCenter)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖y.2.2.2 - x.2.2.2‖ + ‖x.2.2.2 - complexify S.parameterCenter‖ := norm_add_le _ _
      _ < pr + d := by linarith [hx.2.2.2]

private theorem sep_norm_flagShiftFrom_le {E : FlagChartExtension D} (j : ℕ)
    (μ : Space m) (x : ComplexSpace (n + k)) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ l : Fin m, j ≤ l.val → |(flagScales E x l).re| ≤ s) :
    ‖flagShiftFrom E j μ x‖ ≤ Real.exp ((∑ l, |μ l|) * s) := by
  have hnormArg :
      (-(∑ l : Fin m, if j ≤ l.val then (μ l : ℂ) * flagScales E x l else 0)).re =
        ∑ l : Fin m, if j ≤ l.val then -μ l * (flagScales E x l).re else 0 := by
    rw [Complex.neg_re, Complex.re_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hj : j ≤ l.val
    · simp only [if_pos hj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    · simp [hj]
  have hnorm : ‖flagShiftFrom E j μ x‖ =
      Real.exp (∑ l : Fin m, if j ≤ l.val then -μ l * (flagScales E x l).re else 0) := by
    unfold flagShiftFrom
    rw [Complex.norm_exp, hnormArg]
  have hsum' : (∑ l : Fin m, if j ≤ l.val then -μ l * (flagScales E x l).re else 0) ≤
      ∑ l : Fin m, |μ l| * s := by
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases hj : j ≤ l.val
    · rw [if_pos hj]
      calc
        -μ l * (flagScales E x l).re ≤ |μ l * (flagScales E x l).re| := by
          nlinarith [neg_le_abs (μ l * (flagScales E x l).re)]
        _ = |μ l| * |(flagScales E x l).re| := abs_mul _ _
        _ ≤ |μ l| * s := mul_le_mul_of_nonneg_left (hs l hj) (abs_nonneg _)
    · rw [if_neg hj]
      positivity
  rw [hnorm]
  apply Real.exp_le_exp.mpr
  calc
    (∑ l : Fin m, if j ≤ l.val then -μ l * (flagScales E x l).re else 0) ≤
        ∑ l : Fin m, |μ l| * s := hsum'
    _ = (∑ l : Fin m, |μ l|) * s := by rw [Finset.sum_mul]

private lemma sep_flagFirstIndex_le_of_ne_zero {ν : Space m} (i : Fin m) (hi : ν i ≠ 0) :
    flagFirstIndex ν ≤ i.val := by
  classical
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := ⟨i.val, i.isLt, by simpa using hi⟩
  have hfind : flagFirstIndex ν = Nat.find hex := by
    simp only [flagFirstIndex]
    exact dif_pos hex
  rw [hfind]
  exact Nat.find_min' hex ⟨i.isLt, by simpa using hi⟩

/-- A function holomorphic on a set containing a ball of radius `2 ρ` is bounded on the concentric ball of radius `3/2 ρ`. -/
private theorem sep_exists_bound_of_ball_inside {N : ℕ} {f : ComplexSpace N → ℂ} {U : Set (ComplexSpace N)}
    (hf : AnalyticOnNhd ℂ f U) {c : ComplexSpace N} {ρ : ℝ} (hρ : 0 < ρ)
    (hU : Metric.ball c (2 * ρ) ⊆ U) : ∃ K : ℝ, ∀ w ∈ Metric.ball c (3 / 2 * ρ), ‖f w‖ ≤ K := by
  have hsub : Metric.closedBall c (3 / 2 * ρ) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hU
  obtain ⟨K, hK⟩ := (isCompact_closedBall c (3 / 2 * ρ)).exists_bound_of_continuousOn
    (fun w hw => (hf w (hsub hw)).continuousAt.continuousWithinAt)
  exact ⟨K, fun w hw => hK w (Metric.ball_subset_closedBall hw)⟩

/-- The separated ordinary factors are bounded on the inner chart ball. -/
private theorem sep_factor_bound (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) :
    ∃ K₁ : ℝ, ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (3 / 2 * X.radius), ∀ t,
      ‖mixedSepFactor X.baseData c₀ ν (X.baseRooms.size ν) (X.baseRooms.dec ν) t w‖ ≤ K₁ := by
  have h4 : Metric.ball (fun j => (b j : ℂ)) (2 * (2 * X.radius)) ⊆ X.baseData.ordinaryDomain := by
    rw [show 2 * (2 * X.radius) = 4 * X.radius by ring]; exact X.ball_inside
  choose Kt hKt using fun t : Fin (X.baseRooms.size ν + 2 * m + 2) =>
    sep_exists_bound_of_ball_inside
      (analyticOnNhd_mixedSepFactor X.baseData c₀ ν (X.baseRooms.size ν) (X.baseRooms.dec ν) t)
      (by linarith [X.radius_pos]) h4
  have hsub : Metric.ball (fun j => (b j : ℂ)) (3 / 2 * X.radius) ⊆
      Metric.ball (fun j => (b j : ℂ)) (3 / 2 * (2 * X.radius)) :=
    Metric.ball_subset_ball (by linarith [X.radius_pos])
  refine ⟨∑ t, |Kt t|, fun w hw t => (hKt t w (hsub hw)).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun t => |Kt t|) (fun t _ => abs_nonneg _) (Finset.mem_univ t)

/-- The ordinary parts of both clocks are bounded on the inner chart ball. -/
private theorem sep_clock_bound (X : MixedSeparatedChart G c₀ word A) :
    ∃ K₀ : ℝ, ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (3 / 2 * X.radius), ∀ i,
      ‖(X.baseData.clock i).value w‖ ≤ K₀ := by
  have hinside : ∀ i, Metric.ball (fun j => (b j : ℂ)) (2 * (2 * X.radius)) ⊆
      (X.baseData.clock i).domain := by
    intro i w hw
    have h := X.ball_inside (by rw [show 4 * X.radius = 2 * (2 * X.radius) by ring]; exact hw)
    fin_cases i
    · exact h.1.1.2
    · exact h.1.2
  choose Kc hKc using fun i : Fin 2 =>
    sep_exists_bound_of_ball_inside (X.baseData.clock i).analytic (by linarith [X.radius_pos]) (hinside i)
  have hsub : Metric.ball (fun j => (b j : ℂ)) (3 / 2 * X.radius) ⊆
      Metric.ball (fun j => (b j : ℂ)) (3 / 2 * (2 * X.radius)) :=
    Metric.ball_subset_ball (by linarith [X.radius_pos])
  refine ⟨∑ i, |Kc i|, fun w hw i => (hKc i w (hsub hw)).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i => |Kc i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)


private theorem sep_point_motion (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (Q : ℕ)
    (dec : Fin Q → ℚ × ℕ × ℕ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (j : Fin m) (W ε : ℝ), 1 ≤ W → 0 < ε → ε ≤ 1 →
      ∀ x₀ x : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) X.radius →
        (∀ l, j ≤ l → ‖flagScales X.baseExtension x₀ l‖ ≤ W) →
        ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) →
        complexOrdinaryPart x ∈ X.baseData.ordinaryDomain ∧
        complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * X.radius) ∧
        ‖(X.baseData.point x).2 - (X.baseData.point x₀).2‖ ≤ ε ∧
        (∀ i, ‖(X.baseData.clock i).value (complexOrdinaryPart x) -
          (X.baseData.clock i).value (complexOrdinaryPart x₀)‖ ≤ ε) ∧
        (∀ l, j ≤ l → ‖flagScales X.baseExtension x l - flagScales X.baseExtension x₀ l‖ ≤ ε) ∧
        ∀ t, ‖mixedSepFactor X.baseData c₀ ν Q dec t (complexOrdinaryPart x) -
          mixedSepFactor X.baseData c₀ ν Q dec t (complexOrdinaryPart x₀)‖ ≤ ε := by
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
    exact sep_exists_bound_of_ball_inside (X.baseExtension.background_analytic l)
      (mul_pos (by norm_num) X.radius_pos) hwideExtension
  have hclock_exists : ∀ i : Fin 2, ∃ M : ℝ, ∀ w ∈ Metric.ball c (3 / 2 * (2 * X.radius)),
      ‖(X.baseData.clock i).value w‖ ≤ M := by
    intro i
    exact sep_exists_bound_of_ball_inside (X.baseData.clock i).analytic
      (mul_pos (by norm_num) X.radius_pos) (hwideClock i)
  have hbounded_exists : ∀ i : Fin a, ∃ M : ℝ, ∀ w ∈ Metric.ball c (3 / 2 * (2 * X.radius)),
      ‖(X.baseData.bounded i).value w‖ ≤ M := by
    intro i
    exact sep_exists_bound_of_ball_inside (X.baseData.bounded i).analytic
      (mul_pos (by norm_num) X.radius_pos) (hwideBounded i)
  have hfactor_exists : ∀ t : Fin (Q + 2 * m + 2), ∃ M : ℝ,
      ∀ w ∈ Metric.ball c (3 / 2 * (2 * X.radius)),
        ‖mixedSepFactor X.baseData c₀ ν Q dec t w‖ ≤ M := by
    intro t
    exact sep_exists_bound_of_ball_inside (analyticOnNhd_mixedSepFactor X.baseData c₀ ν Q dec t)
      (mul_pos (by norm_num) X.radius_pos) hwideData
  choose Mbg hMbg using hbg_exists
  choose Mclock hMclock using hclock_exists
  choose Mbounded hMbounded using hbounded_exists
  choose Mfactor hMfactor using hfactor_exists
  let Bbg : ℝ := ∑ l : Fin m, |Mbg l|
  let Bclock : ℝ := ∑ i : Fin 2, |Mclock i|
  let Bbounded : ℝ := ∑ i : Fin a, |Mbounded i|
  let Bfactor : ℝ := ∑ t : Fin (Q + 2 * m + 2), |Mfactor t|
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
      ‖mixedSepFactor X.baseData c₀ ν Q dec t w‖ ≤ Bfactor := by
    intro w hw t
    calc
      ‖mixedSepFactor X.baseData c₀ ν Q dec t w‖ ≤ |Mfactor t| :=
        (hMfactor t w (hsub3 hw)).trans (le_abs_self _)
      _ ≤ Bfactor := Finset.single_le_sum (f := fun q : Fin (Q + 2 * m + 2) => |Mfactor q|)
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
  have hfactorDiff : ∀ t, DifferentiableOn ℂ (fun w => mixedSepFactor X.baseData c₀ ν Q dec t w)
      (Metric.ball c (3 * X.radius)) := by
    intro t w hw
    exact (analyticOnNhd_mixedSepFactor X.baseData c₀ ν Q dec t w (h3data hw)).differentiableAt.differentiableWithinAt
  let Lbg : ℝ := 4 * Bbg / (3 * X.radius)
  let Lclock : ℝ := 4 * Bclock / (3 * X.radius)
  let Lbounded : ℝ := 4 * Bbounded / (3 * X.radius)
  let Lfactor : ℝ := 4 * Bfactor / (3 * X.radius)
  let Lpoint : ℝ := ‖sepCoefficientLayoutCLM (C := C)‖ * Lbounded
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
    simpa [Lbg] using sep_lipschitz_of_bounded_ball hρ3 (hbgDiff l)
      (fun w hw => hBbg w hw l) hw' hz'
  have hclockLip {w z : ComplexSpace n} (hw : w ∈ Metric.closedBall c (3 / 2 * X.radius))
      (hz : z ∈ Metric.closedBall c (3 / 2 * X.radius)) (i : Fin 2) :
      ‖(X.baseData.clock i).value w - (X.baseData.clock i).value z‖ ≤ Lclock * ‖w - z‖ := by
    have hw' : w ∈ Metric.closedBall c (3 * X.radius / 2) := by
      simpa only [show 3 * X.radius / 2 = 3 / 2 * X.radius by ring] using hw
    have hz' : z ∈ Metric.closedBall c (3 * X.radius / 2) := by
      simpa only [show 3 * X.radius / 2 = 3 / 2 * X.radius by ring] using hz
    simpa [Lclock] using sep_lipschitz_of_bounded_ball hρ3 (hclockDiff i)
      (fun w hw => hBclock w hw i) hw' hz'
  have hboundedLip {w z : ComplexSpace n} (hw : w ∈ Metric.closedBall c (3 / 2 * X.radius))
      (hz : z ∈ Metric.closedBall c (3 / 2 * X.radius)) (i : Fin a) :
      ‖(X.baseData.bounded i).value w - (X.baseData.bounded i).value z‖ ≤ Lbounded * ‖w - z‖ := by
    have hw' : w ∈ Metric.closedBall c (3 * X.radius / 2) := by
      simpa only [show 3 * X.radius / 2 = 3 / 2 * X.radius by ring] using hw
    have hz' : z ∈ Metric.closedBall c (3 * X.radius / 2) := by
      simpa only [show 3 * X.radius / 2 = 3 / 2 * X.radius by ring] using hz
    simpa [Lbounded] using sep_lipschitz_of_bounded_ball hρ3 (hboundedDiff i)
      (fun w hw => hBbounded w hw i) hw' hz'
  have hfactorLip {w z : ComplexSpace n} (hw : w ∈ Metric.closedBall c (3 / 2 * X.radius))
      (hz : z ∈ Metric.closedBall c (3 / 2 * X.radius)) (t : Fin (Q + 2 * m + 2)) :
      ‖mixedSepFactor X.baseData c₀ ν Q dec t w - mixedSepFactor X.baseData c₀ ν Q dec t z‖ ≤ Lfactor * ‖w - z‖ := by
    have hw' : w ∈ Metric.closedBall c (3 * X.radius / 2) := by
      simpa only [show 3 * X.radius / 2 = 3 / 2 * X.radius by ring] using hw
    have hz' : z ∈ Metric.closedBall c (3 * X.radius / 2) := by
      simpa only [show 3 * X.radius / 2 = 3 / 2 * X.radius by ring] using hz
    simpa [Lfactor] using sep_lipschitz_of_bounded_ball hρ3 (hfactorDiff t)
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
      ‖(X.baseData.clock i).value w - (X.baseData.clock i).value w₀‖ ≤ ε := by
    intro i
    have hbase := hclockLip hwclosed hw₀closed i
    have hbase' : ‖(X.baseData.clock i).value w - (X.baseData.clock i).value w₀‖ ≤
        Lclock * ‖w - w₀‖ := by
      simpa [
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
    have hmap : sepCoefficientLayoutCLM C
        (fun i => (X.baseData.bounded i).value w - (X.baseData.bounded i).value w₀) =
        (mixedComplexLayout C (fun i => (X.baseData.bounded i).value w)).2 -
          (mixedComplexLayout C (fun i => (X.baseData.bounded i).value w₀)).2 := by
      rw [hvec, map_sub, sepCoefficientLayoutCLM_apply, sepCoefficientLayoutCLM_apply]
    calc
      _ = ‖sepCoefficientLayoutCLM (C := C)
          (fun i => (X.baseData.bounded i).value w - (X.baseData.bounded i).value w₀)‖ := by
            rw [hmap]
      _ ≤ ‖sepCoefficientLayoutCLM (C := C)‖ *
          ‖fun i : Fin a => (X.baseData.bounded i).value w - (X.baseData.bounded i).value w₀‖ :=
            (sepCoefficientLayoutCLM (C := C)).le_opNorm _
      _ ≤ ‖sepCoefficientLayoutCLM (C := C)‖ * (Lbounded * ‖w - w₀‖) :=
            mul_le_mul_of_nonneg_left hboundedVals (norm_nonneg _)
      _ = Lpoint * ‖w - w₀‖ := by dsimp [Lpoint]; ring
  have hpointMove : ‖(X.baseData.point x).2 - (X.baseData.point x₀).2‖ ≤ ε := by
    have hbase : ‖(X.baseData.point x).2 - (X.baseData.point x₀).2‖ ≤ Lpoint * ‖w - w₀‖ := by
      simpa [MixedChartData.point,
        MixedChartData.restrict, FlagChartExtension.restrict, FlagOrdinaryExtension.restrict] using hpointBase
    exact (hbase.trans (mul_le_mul_of_nonneg_left hOrdMove hLpoint0)).trans
      (hLdist Lpoint hC₀point)
  have hfactorMove : ∀ t : Fin (Q + 2 * m + 2),
      ‖mixedSepFactor X.baseData c₀ ν Q dec t w - mixedSepFactor X.baseData c₀ ν Q dec t w₀‖ ≤ ε := by
    intro t
    have hbase := hfactorLip hwclosed hw₀closed t
    have hbase' : ‖mixedSepFactor X.baseData c₀ ν Q dec t w - mixedSepFactor X.baseData c₀ ν Q dec t w₀‖ ≤
        Lfactor * ‖w - w₀‖ := by
      exact hbase
    exact (hbase'.trans (mul_le_mul_of_nonneg_left hOrdMove hLfactor0)).trans
      (hLdist Lfactor hC₀factor)
  let δ : ℝ := (Lbg + 1) * d
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hBgMove : ∀ l : Fin m,
      ‖X.baseExtension.background w l - X.baseExtension.background w₀ l‖ ≤ δ := by
    intro l
    have hbase := hbgLip hwclosed hw₀closed l
    have hbase' : ‖X.baseExtension.background w l - X.baseExtension.background w₀ l‖ ≤
        Lbg * ‖w - w₀‖ := by
      simpa using hbase
    calc
      ‖X.baseExtension.background w l - X.baseExtension.background w₀ l‖ ≤ Lbg * d :=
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
    exact sep_scale_error_bound m hLbg0 (by positivity) hC₀one hW hC₀scale hC₀Bscale
      hε.le (le_of_lt hdist)
  have hZ : ∀ l, j ≤ l → ‖flagScales X.baseExtension x₀ l‖ ≤ W := hsc₀
  have hfreeMove' : ∀ l, j ≤ F.freeNode l →
      ‖complexFreePart x l - complexFreePart x₀ l‖ ≤ δ := by
    intro l _
    exact hfreeMove l
  have hδsmall : δ * (4 * (1 + ∑ i, ∑ l, |F.coefficient i l|) * W) ^ m ≤ 1 := by
    simpa [Sc] using hδQ.trans hε1
  have hscale := sep_scaleVector_perturb F j hW hδ0 hZ hBgMove hfreeMove' hδsmall
  have hscaleMove : ∀ l, j ≤ l →
      ‖flagScales X.baseExtension x l - flagScales X.baseExtension x₀ l‖ ≤ ε := by
    intro l hl
    have h := hscale l hl
    calc
      ‖flagScales X.baseExtension x l - flagScales X.baseExtension x₀ l‖ ≤
          δ * (4 * (1 + Sc) * W) ^ m := by
        simpa only [flagScales] using h
      _ ≤ ε := hδQ
  refine ⟨hwdomain, hwball, hpointMove, ?_, hscaleMove, hfactorMove⟩
  intro i
  exact hclockMove i

private structure MotionPresentation {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (E : FlagChartExtension D) where
  count : ℕ
  exponent : Fin count → Space m
  factor : Fin count → ComplexSpace n → ℂ

private theorem flagFirstIndex_zero_of_lt_local {m : ℕ} {μ : Space m} {l : ℕ}
    (hl : l < m) (h : l < flagFirstIndex μ) : μ ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, μ ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  rw [show flagFirstIndex μ = Nat.find hex by
    unfold flagFirstIndex
    rw [dif_pos hex]] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

private theorem flagShiftFrom_eq_of_zero_before_local {E : FlagChartExtension D} (j : ℕ)
    (μ : Space m) (h : ∀ l : Fin m, l.val < j → μ l = 0) (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 μ x = flagShiftFrom E j μ x := by
  classical
  unfold flagShiftFrom
  have hsum : (∑ l : Fin m, if 0 ≤ l.val then (μ l : ℂ) * flagScales E x l else 0) =
      ∑ l : Fin m, if j ≤ l.val then (μ l : ℂ) * flagScales E x l else 0 := by
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l.val < j
    · rw [h l hl]
      simp [not_le_of_gt hl]
    · have hge : j ≤ l.val := Nat.le_of_not_lt hl
      simp [hge]
  rw [hsum]

namespace MotionPresentation

variable {E : FlagChartExtension D}

private def Early (P : MotionPresentation E) (j : ℕ) (t : Fin P.count) : Prop :=
  flagFirstIndex (P.exponent t) < j

private def argument (P : MotionPresentation E) (t : Fin P.count) (x : ComplexSpace (n + k)) : ℂ :=
  flagShiftFrom E 0 (P.exponent t) x * P.factor t (complexOrdinaryPart x)

private def shifted (P : MotionPresentation E) (j : ℕ) (t : Fin P.count)
    (x : ComplexSpace (n + k)) : ℂ :=
  flagShiftFrom E j (P.exponent t) x * P.factor t (complexOrdinaryPart x)

private def pointAt (P : MotionPresentation E) (j : ℕ) (x : ComplexSpace (n + k)) :
    (Fin P.count → ℂ) × ComplexSpace n := by
  classical
  exact ((fun t => if P.Early j t then 0 else P.argument t x), complexOrdinaryPart x)

private theorem argument_eq_shifted (P : MotionPresentation E) (j : ℕ)
    (t : Fin P.count) (ht : ¬ P.Early j t) (x : ComplexSpace (n + k)) :
    P.argument t x = P.shifted j t x := by
  unfold MotionPresentation.argument MotionPresentation.shifted
  rw [flagShiftFrom_eq_of_zero_before_local (E := E) j (P.exponent t) ?_ x]
  intro l hl
  have hle : j ≤ flagFirstIndex (P.exponent t) := Nat.le_of_not_gt ht
  exact flagFirstIndex_zero_of_lt_local l.isLt (lt_of_lt_of_le hl hle)

end MotionPresentation

private theorem motionPresentation_argument_eq_shifted_local {E : FlagChartExtension D}
    (P : MotionPresentation E) (j : ℕ)
    (t : Fin P.count) (ht : ¬ P.Early j t) (x : ComplexSpace (n + k)) :
    P.argument t x = P.shifted j t x := MotionPresentation.argument_eq_shifted P j t ht x

set_option maxHeartbeats 1000000 in
private theorem sep_pointAt_slot_motion (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ)
    (K₁ K₀ : ℝ) :
    ∃ c₁ κ₁ : ℝ, 0 ≤ c₁ ∧ 0 < κ₁ ∧ ∀ (s ε : ℝ) (x₀ x : ComplexSpace (n + k)), 0 ≤ s → 0 ≤ ε →
      (∀ l : Fin m, j ≤ l.val → |(flagScales X.baseExtension x₀ l).re| ≤ s) →
      (∀ l : Fin m, j ≤ l.val → ‖flagScales X.baseExtension x l - flagScales X.baseExtension x₀ l‖ ≤ ε) →
      (∀ t, ‖mixedSepFactor X.baseData c₀ ν (X.baseRooms.size ν) (X.baseRooms.dec ν) t
        (complexOrdinaryPart x)‖ ≤ K₁) →
      (∀ t, ‖mixedSepFactor X.baseData c₀ ν (X.baseRooms.size ν) (X.baseRooms.dec ν) t (complexOrdinaryPart x) -
        mixedSepFactor X.baseData c₀ ν (X.baseRooms.size ν) (X.baseRooms.dec ν) t
          (complexOrdinaryPart x₀)‖ ≤ ε) →
      ‖(X.baseData.clock 0).value (complexOrdinaryPart x₀)‖ ≤ K₀ →
      ‖(X.baseData.clock 0).value (complexOrdinaryPart x) - (X.baseData.clock 0).value (complexOrdinaryPart x₀)‖ ≤ ε →
      ε * κ₁ * Real.exp (c₁ * s) ≤ 1 →
      (∀ t, ‖((X.baseRooms.presentation ν hν).pointAt j x).1 t -
        ((X.baseRooms.presentation ν hν).pointAt j x₀).1 t‖ ≤ ε * κ₁ * Real.exp (c₁ * s)) ∧
      ∀ t, ‖((X.baseRooms.presentation ν hν).pointAt j x).1 t‖ ≤ |K₁| * Real.exp (c₁ * s) * Real.exp 1 := by
  classical
  let P : MotionPresentation X.baseExtension := {
    count := X.baseRooms.size ν + 2 * m + 2
    exponent := mixedSepExponent A c₀ ν (X.baseRooms.size ν) (X.baseRooms.dec ν)
    factor := mixedSepFactor X.baseData c₀ ν (X.baseRooms.size ν) (X.baseRooms.dec ν)
  }
  let T : ℝ := ∑ t : Fin P.count, ∑ l : Fin m, |P.exponent t l|
  let R₀ : ℝ := ∑ l : Fin m, |mixedRatioCoeff A l|
  let L : ℝ := mixedLeadCoeff A
  let c : ℝ := 2 * T + 2
  let M : ℝ := 1 + R₀ + (1 + |K₀|) / L
  let B₀ : ℝ := 2 * T * |K₁| + 1
  let κ : ℝ := 8 * M * (B₀ + |K₁| * Real.exp 1 + 1) + c + 1
  have hL : 0 < L := mixedLeadCoeff_pos A
  have hT : 0 ≤ T := by
    dsimp [T]
    exact Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hR : 0 ≤ R₀ := by
    dsimp [R₀]
    exact Finset.sum_nonneg fun l _ => abs_nonneg _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hfrac0 : 0 ≤ (1 + |K₀|) / L := div_nonneg (by positivity) hL.le
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [hR, hfrac0]
  have hB : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hκ : 0 < κ := by dsimp [κ, c, M, R₀, B₀]; positivity
  have hTterm (t : Fin P.count) : 0 ≤ ∑ l : Fin m, |P.exponent t l| :=
    Finset.sum_nonneg fun l _ => abs_nonneg _
  have hTbound (t : Fin P.count) : (∑ l : Fin m, |P.exponent t l|) ≤ T := by
    dsimp [T]
    exact Finset.single_le_sum (f := fun u : Fin P.count => ∑ l : Fin m, |P.exponent u l|)
      (fun u _ => hTterm u) (Finset.mem_univ t)
  have hTc : T ≤ c := by dsimp [c]; linarith
  have hκwide : 4 * M * (B₀ + |K₁| * Real.exp 1 + 1) ≤ κ := by
    dsimp [κ]
    have hfactor : 0 ≤ M * (B₀ + |K₁| * Real.exp 1 + 1) := by positivity
    nlinarith [hc, hfactor]
  have hκMB : 4 * M * B₀ ≤ κ := by
    have hBfactor : M * B₀ ≤ M * (B₀ + |K₁| * Real.exp 1 + 1) :=
      mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg K₁, Real.exp_nonneg (1 : ℝ)]) hM
    nlinarith [hκwide, hBfactor]
  have hRB : R₀ * B₀ ≤ κ / 4 := by
    have hRle : R₀ ≤ M := by dsimp [M]; linarith [hR, hfrac0]
    have hRBM : R₀ * B₀ ≤ M * B₀ := mul_le_mul_of_nonneg_right hRle hB
    nlinarith [hRBM, hκMB]
  have hK0Coeff : |K₀| / L ≤ M := by
    calc
      |K₀| / L ≤ (1 + |K₀|) / L :=
        div_le_div_of_nonneg_right (by linarith [abs_nonneg K₀]) hL.le
      _ ≤ M := by dsimp [M]; nlinarith [hR, hL]
  have hK0B : (|K₀| / L) * B₀ ≤ κ / 4 := by
    calc
      (|K₀| / L) * B₀ ≤ M * B₀ := mul_le_mul_of_nonneg_right hK0Coeff hB
      _ ≤ κ / 4 := by nlinarith [hκMB]
  have hMinv : 1 / L ≤ M := by
    calc
      1 / L ≤ (1 + |K₀|) / L :=
        div_le_div_of_nonneg_right (by linarith [abs_nonneg K₀]) hL.le
      _ ≤ M := by dsimp [M]; nlinarith [hR, hL]
  have hKexp : 0 ≤ |K₁| * Real.exp 1 := mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
  have hKexpM : |K₁| * Real.exp 1 / L ≤ M * (|K₁| * Real.exp 1) := by
    calc
      |K₁| * Real.exp 1 / L = (1 / L) * (|K₁| * Real.exp 1) := by ring
      _ ≤ M * (|K₁| * Real.exp 1) := mul_le_mul_of_nonneg_right hMinv hKexp
  have hKexpκ : |K₁| * Real.exp 1 / L ≤ κ / 4 := by
    have hMfactor : M * (|K₁| * Real.exp 1) ≤ M * (B₀ + |K₁| * Real.exp 1 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [hB]) hM
    calc
      |K₁| * Real.exp 1 / L ≤ M * (|K₁| * Real.exp 1) := hKexpM
      _ ≤ M * (B₀ + |K₁| * Real.exp 1 + 1) := hMfactor
      _ ≤ κ / 4 := by nlinarith [hκwide]
  have hTκ : T ≤ κ := by
    have hpos : 0 ≤ 8 * M * (B₀ + |K₁| * Real.exp 1 + 1) := by positivity
    dsimp [κ, c]
    nlinarith [hT, hpos]
  have hBκ : B₀ ≤ κ := by
    have hMB : B₀ ≤ M * B₀ := by nlinarith [hM1, hB]
    nlinarith [hMB, hκMB]
  refine ⟨c, κ, hc, hκ, ?_⟩
  intro s ε x₀ x hs hε hre0 hmove hfac hfacmove hclock0 hclockmove hsmall
  let H : ℝ := ε * κ * Real.exp (c * s)
  let δ : ℝ := ε * Real.exp (c * s) * B₀
  have hHnonneg : 0 ≤ H := by dsimp [H]; positivity
  have hexpBase : 1 ≤ Real.exp (c * s) := Real.one_le_exp_iff.mpr (mul_nonneg hc hs)
  have hεκprod : ε * κ ≤ 1 := by
    calc
      ε * κ = (ε * κ) * 1 := by ring
      _ ≤ (ε * κ) * Real.exp (c * s) :=
        mul_le_mul_of_nonneg_left hexpBase (mul_nonneg hε hκ.le)
      _ ≤ 1 := hsmall
  have hTε : T * ε ≤ 1 := by
    calc
      T * ε ≤ κ * ε := mul_le_mul_of_nonneg_right hTκ hε
      _ = ε * κ := by ring
      _ ≤ 1 := hεκprod
  have hLtε (t : Fin P.count) : (∑ l : Fin m, |P.exponent t l|) * ε ≤ 1 := by
    calc
      (∑ l : Fin m, |P.exponent t l|) * ε ≤ T * ε := mul_le_mul_of_nonneg_right (hTbound t) hε
      _ ≤ 1 := hTε
  have hRealX (l : Fin m) (hl : j ≤ l.val) :
      |(flagScales X.baseExtension x l).re| ≤ s + ε := by
    have hd : |(flagScales X.baseExtension x l - flagScales X.baseExtension x₀ l).re| ≤ ε :=
      (Complex.abs_re_le_norm _).trans (hmove l hl)
    have heq : (flagScales X.baseExtension x l).re =
        (flagScales X.baseExtension x₀ l).re + (flagScales X.baseExtension x l - flagScales X.baseExtension x₀ l).re := by
      simp [Complex.sub_re]
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add (hre0 l hl) hd)
  have hfacx (t : Fin P.count) : ‖P.factor t (complexOrdinaryPart x)‖ ≤ |K₁| := by
    simpa [P] using (hfac t).trans (le_abs_self K₁)
  have hclockAbs : ‖(X.baseData.clock 0).value (complexOrdinaryPart x₀)‖ ≤ |K₀| :=
    hclock0.trans (le_abs_self K₀)
  have hclockDiff : ‖(X.baseData.clock 0).value (complexOrdinaryPart x) -
      (X.baseData.clock 0).value (complexOrdinaryPart x₀)‖ ≤ ε := hclockmove
  have hpointNorm (t : Fin P.count) :
      ‖(P.pointAt j x).1 t‖ ≤ |K₁| * Real.exp (T * (s + ε)) := by
    by_cases ht : P.Early j t
    · change ‖if P.Early j t then (0 : ℂ) else P.argument t x‖ ≤ _
      rw [if_pos ht]
      simp only [norm_zero]
      positivity
    · change ‖if P.Early j t then (0 : ℂ) else P.argument t x‖ ≤ _
      rw [if_neg ht, motionPresentation_argument_eq_shifted_local P j t ht x,
        MotionPresentation.shifted, norm_mul]
      have hshift := sep_norm_flagShiftFrom_le (E := X.baseExtension) j (P.exponent t) x
        (add_nonneg hs hε) (fun l hl => hRealX l hl)
      have hexp : Real.exp ((∑ l : Fin m, |P.exponent t l|) * (s + ε)) ≤
          Real.exp (T * (s + ε)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hTbound t) (add_nonneg hs hε))
      calc
        ‖flagShiftFrom X.baseExtension j (P.exponent t) x‖ * ‖P.factor t (complexOrdinaryPart x)‖ ≤
            Real.exp (T * (s + ε)) * |K₁| :=
          mul_le_mul (hshift.trans hexp) (hfacx t) (norm_nonneg _) (Real.exp_pos _).le
        _ = |K₁| * Real.exp (T * (s + ε)) := by ring
  have hExpVal : Real.exp (T * (s + ε)) ≤ Real.exp (c * s) * Real.exp 1 := by
    have hTs : T * s ≤ c * s := mul_le_mul_of_nonneg_right hTc hs
    have harg : T * (s + ε) ≤ c * s + 1 := by
      calc
        T * (s + ε) = T * s + T * ε := by ring
        _ ≤ c * s + 1 := add_le_add hTs hTε
    calc
      Real.exp (T * (s + ε)) ≤ Real.exp (c * s + 1) := Real.exp_le_exp.mpr harg
      _ = Real.exp (c * s) * Real.exp 1 := by rw [Real.exp_add]
  have hpointNormUniform (t : Fin P.count) :
      ‖(P.pointAt j x).1 t‖ ≤ |K₁| * Real.exp (c * s) * Real.exp 1 := by
    calc
      ‖(P.pointAt j x).1 t‖ ≤ |K₁| * Real.exp (T * (s + ε)) := hpointNorm t
      _ ≤ |K₁| * (Real.exp (c * s) * Real.exp 1) :=
        mul_le_mul_of_nonneg_left hExpVal (abs_nonneg _)
      _ = |K₁| * Real.exp (c * s) * Real.exp 1 := by ring
  have hpointDiff (t : Fin P.count) :
      ‖(P.pointAt j x).1 t - (P.pointAt j x₀).1 t‖ ≤ δ := by
    by_cases ht : P.Early j t
    · change ‖(if P.Early j t then (0 : ℂ) else P.argument t x) -
        (if P.Early j t then (0 : ℂ) else P.argument t x₀)‖ ≤ _
      rw [if_pos ht, if_pos ht]
      simp only [sub_self, norm_zero]
      dsimp [δ]
      positivity
    · change ‖(if P.Early j t then (0 : ℂ) else P.argument t x) -
        (if P.Early j t then (0 : ℂ) else P.argument t x₀)‖ ≤ _
      rw [if_neg ht, if_neg ht]
      let μ : Space m := P.exponent t
      let Lt : ℝ := ∑ l : Fin m, |μ l|
      let w : ℂ := -∑ l : Fin m, if j ≤ l.val then
        (μ l : ℂ) * (flagScales X.baseExtension x l - flagScales X.baseExtension x₀ l) else 0
      have hLt : Lt ≤ T := by
        dsimp [Lt, μ]
        exact hTbound t
      have hLtSmall : Lt * ε ≤ 1 := by
        dsimp [Lt, μ]
        exact hLtε t
      have hsum : (∑ l : Fin m, if j ≤ l.val then (μ l : ℂ) * flagScales X.baseExtension x l else 0) =
          (∑ l : Fin m, if j ≤ l.val then (μ l : ℂ) * flagScales X.baseExtension x₀ l else 0) +
          (∑ l : Fin m, if j ≤ l.val then (μ l : ℂ) *
            (flagScales X.baseExtension x l - flagScales X.baseExtension x₀ l) else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l _
        by_cases hl : j ≤ l.val
        · simp [hl]
          ring
        · simp [hl]
      have hshift : flagShiftFrom X.baseExtension j μ x =
          flagShiftFrom X.baseExtension j μ x₀ * Complex.exp w := by
        unfold flagShiftFrom
        rw [hsum, neg_add, Complex.exp_add]
      have hw : ‖w‖ ≤ Lt * ε := by
        calc
          ‖w‖ = ‖∑ l : Fin m, if j ≤ l.val then
              (μ l : ℂ) * (flagScales X.baseExtension x l - flagScales X.baseExtension x₀ l) else 0‖ := by
                simp [w]
          _ ≤ ∑ l : Fin m, ‖if j ≤ l.val then
              (μ l : ℂ) * (flagScales X.baseExtension x l - flagScales X.baseExtension x₀ l) else 0‖ :=
                norm_sum_le _ _
          _ ≤ ∑ l : Fin m, |μ l| * ε := by
            apply Finset.sum_le_sum
            intro l _
            by_cases hl : j ≤ l.val
            · rw [if_pos hl, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hmove l hl) (abs_nonneg _)
            · rw [if_neg hl]
              simpa using mul_nonneg (abs_nonneg (μ l)) hε
          _ = Lt * ε := by dsimp [Lt]; rw [Finset.sum_mul]
      have hwsmall : ‖w‖ ≤ 1 := hw.trans hLtSmall
      have hexpdiff : ‖Complex.exp w - 1‖ ≤ 2 * (Lt * ε) :=
        (Complex.norm_exp_sub_one_le hwsmall).trans
          (mul_le_mul_of_nonneg_left hw (by norm_num))
      have hshift0 := sep_norm_flagShiftFrom_le (E := X.baseExtension) j μ x₀ hs
        (fun l hl => hre0 l hl)
      have hargx : P.argument t x = flagShiftFrom X.baseExtension j μ x *
          P.factor t (complexOrdinaryPart x) := by
        rw [motionPresentation_argument_eq_shifted_local P j t ht x]
        rfl
      have hargx₀ : P.argument t x₀ = flagShiftFrom X.baseExtension j μ x₀ *
          P.factor t (complexOrdinaryPart x₀) := by
        rw [motionPresentation_argument_eq_shifted_local P j t ht x₀]
        rfl
      have hdecomp : P.argument t x - P.argument t x₀ =
          flagShiftFrom X.baseExtension j μ x₀ *
            ((Complex.exp w - 1) * P.factor t (complexOrdinaryPart x) +
              (P.factor t (complexOrdinaryPart x) - P.factor t (complexOrdinaryPart x₀))) := by
        rw [hargx, hargx₀, hshift]
        ring
      have hinner : ‖(Complex.exp w - 1) * P.factor t (complexOrdinaryPart x) +
          (P.factor t (complexOrdinaryPart x) - P.factor t (complexOrdinaryPart x₀))‖ ≤
          2 * (Lt * ε) * |K₁| + ε := by
        calc
          ‖(Complex.exp w - 1) * P.factor t (complexOrdinaryPart x) +
              (P.factor t (complexOrdinaryPart x) - P.factor t (complexOrdinaryPart x₀))‖ ≤
              ‖(Complex.exp w - 1) * P.factor t (complexOrdinaryPart x)‖ +
                ‖P.factor t (complexOrdinaryPart x) - P.factor t (complexOrdinaryPart x₀)‖ :=
                  norm_add_le _ _
          _ = ‖Complex.exp w - 1‖ * ‖P.factor t (complexOrdinaryPart x)‖ +
                ‖P.factor t (complexOrdinaryPart x) - P.factor t (complexOrdinaryPart x₀)‖ := by rw [norm_mul]
          _ ≤ 2 * (Lt * ε) * |K₁| + ε := by
            exact add_le_add
              (mul_le_mul hexpdiff (hfacx t) (norm_nonneg _) (by positivity))
              (by simpa [P] using hfacmove t)
      have hD : 0 ≤ 2 * Lt * |K₁| + 1 := by positivity
      have hDB : 2 * Lt * |K₁| + 1 ≤ B₀ := by
        dsimp [B₀]
        have hmul := mul_le_mul_of_nonneg_right hLt (by positivity : (0 : ℝ) ≤ 2 * |K₁|)
        nlinarith [hmul]
      have hExp : Real.exp (Lt * s) ≤ Real.exp (c * s) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_trans hLt hTc) hs)
      have hdelta : ‖P.argument t x - P.argument t x₀‖ ≤ δ := by
        rw [hdecomp, norm_mul]
        calc
          ‖flagShiftFrom X.baseExtension j μ x₀‖ *
              ‖(Complex.exp w - 1) * P.factor t (complexOrdinaryPart x) +
                (P.factor t (complexOrdinaryPart x) - P.factor t (complexOrdinaryPart x₀))‖ ≤
              Real.exp (Lt * s) * (2 * (Lt * ε) * |K₁| + ε) :=
                mul_le_mul hshift0 hinner (norm_nonneg _) (Real.exp_pos _).le
          _ = (ε * Real.exp (Lt * s)) * (2 * Lt * |K₁| + 1) := by ring
          _ ≤ (ε * Real.exp (c * s)) * B₀ := by
            have hE' : ε * Real.exp (Lt * s) ≤ ε * Real.exp (c * s) :=
              mul_le_mul_of_nonneg_left hExp hε
            calc
              (ε * Real.exp (Lt * s)) * (2 * Lt * |K₁| + 1) ≤
                  (ε * Real.exp (c * s)) * (2 * Lt * |K₁| + 1) :=
                mul_le_mul_of_nonneg_right hE' hD
              _ ≤ (ε * Real.exp (c * s)) * B₀ :=
                mul_le_mul_of_nonneg_left hDB (mul_nonneg hε (Real.exp_nonneg _))
          _ = δ := by rfl
      exact hdelta
  have hδH : δ ≤ H := by
    dsimp [δ, H]
    calc
      ε * Real.exp (c * s) * B₀ ≤ ε * Real.exp (c * s) * κ :=
        mul_le_mul_of_nonneg_left hBκ (mul_nonneg hε (Real.exp_nonneg _))
      _ = ε * κ * Real.exp (c * s) := by ring
  have hpointDiffH (t : Fin P.count) :
      ‖(P.pointAt j x).1 t - (P.pointAt j x₀).1 t‖ ≤ H := (hpointDiff t).trans hδH
  exact ⟨fun t => hpointDiffH t, fun t => hpointNormUniform t⟩
/-- A real-weighted sum of complex differences is bounded by the total weight times the common bound. -/
private theorem sep_sum_mul_diff_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) (a b : ι → ℂ) {d : ℝ}
    (h : ∀ i ∈ s, ‖a i - b i‖ ≤ d) :
    ‖∑ i ∈ s, (c i : ℂ) * a i - ∑ i ∈ s, (c i : ℂ) * b i‖ ≤ (∑ i ∈ s, |c i|) * d := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

/-- Difference of two complex products. -/
private theorem sep_mul_sub_mul_le (p p0 x x0 : ℂ) :
    ‖p * x - p0 * x0‖ ≤ ‖p - p0‖ * ‖x‖ + ‖p0‖ * ‖x - x0‖ := by
  have h : p * x - p0 * x0 = (p - p0) * x + p0 * (x - x0) := by ring
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

/-- Difference of two inverses, when both arguments are bounded away from zero. -/
private theorem sep_inv_sub_inv_le (a a0 : ℂ) {α α0 : ℝ} (hα : 0 < α) (hα0 : 0 < α0)
    (ha : α ≤ ‖a‖) (ha0 : α0 ≤ ‖a0‖) : ‖a⁻¹ - a0⁻¹‖ ≤ ‖a - a0‖ / (α * α0) := by
  have ha' : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha
    linarith
  have ha0' : a0 ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha0
    linarith
  have h : a⁻¹ - a0⁻¹ = (a0 - a) * (a⁻¹ * a0⁻¹) := by
    field_simp
  have hprod : ‖a⁻¹ * a0⁻¹‖ ≤ (α * α0)⁻¹ := by
    rw [norm_mul, norm_inv, norm_inv, ← mul_inv]
    exact inv_anti₀ (mul_pos hα hα0) (mul_le_mul ha ha0 hα0.le (norm_nonneg _))
  rw [h, norm_mul, norm_sub_rev, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

/-- Norm bounds of `1 + Θ` from the norm of `Θ`. -/
private theorem sep_one_add_norm_bounds (Θ : ℂ) : 1 - ‖Θ‖ ≤ ‖1 + Θ‖ ∧ ‖1 + Θ‖ ≤ 1 + ‖Θ‖ := by
  constructor
  · have h := norm_sub_le (1 + Θ) Θ
    rw [add_sub_cancel_right, norm_one] at h
    linarith
  · have h := norm_add_le (1 : ℂ) Θ
    rw [norm_one] at h
    exact h

set_option maxHeartbeats 4000000 in
/-- Relative motion of the Θ-ratios and the detuning factor of a separated presentation: when the base point has
bounded ratios and detuning factor, and the moved point has slots within `H` of the base slots, slot values bounded by
`B`, clocks within `ε` of the base clocks (bounded by `K` at the base), then the ratios and the detuning factor move
by at most `C (H + ε (B + 1))`. -/
private theorem sep_theta_delta_motion (X : MixedSeparatedChart G c₀ word A) (Q : ℕ) (ρ K : ℝ)
    (hρ : 0 < ρ) (hK0 : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y0 y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) (H ε B : ℝ),
      0 ≤ H → H ≤ 1 → 0 ≤ ε → 0 ≤ B →
      ‖mixedSepThetaL X.baseData Q y0‖ ≤ 3 / 8 → ‖mixedSepThetaH X.baseData c₀ Q y0‖ ≤ 3 / 8 →
      ‖mixedSepDelta X.baseData c₀ Q y0‖ ≤ 3 / 2 * ρ → ‖y0.1 ⟨Q, by omega⟩‖ ≤ 3 / 2 * ρ →
      (∀ t, ‖y.1 t - y0.1 t‖ ≤ H) → (∀ t, ε * ‖y.1 t‖ ≤ ε * B) →
      (∀ i : Fin 2, ‖(X.baseData.clock i).value y.2 - (X.baseData.clock i).value y0.2‖ ≤ ε) →
      (∀ i : Fin 2, ‖(X.baseData.clock i).value y0.2‖ ≤ K) →
      C * (H + ε * (B + 1)) ≤ min (1 / 16) (ρ / 4) →
      ‖mixedSepThetaL X.baseData Q y - mixedSepThetaL X.baseData Q y0‖ ≤ C * (H + ε * (B + 1)) ∧
      ‖mixedSepThetaH X.baseData c₀ Q y - mixedSepThetaH X.baseData c₀ Q y0‖ ≤ C * (H + ε * (B + 1)) ∧
      ‖mixedSepDelta X.baseData c₀ Q y - mixedSepDelta X.baseData c₀ Q y0‖ ≤ C * (H + ε * (B + 1)) := by
  classical
  have hL : 0 < mixedLeadCoeff A := mixedLeadCoeff_pos A
  have hAH : mixedDetuningLeadCoeff A c₀ ≠ 0 := X.detuning_coeff
  have hAHpos : 0 < |mixedDetuningLeadCoeff A c₀| := abs_pos.mpr hAH
  have hR0 : 0 ≤ ∑ l : Fin m, |mixedRatioCoeff A l| := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hD0 : 0 ≤ ∑ l : Fin m, |mixedDetuningRatioCoeff A c₀ l| :=
    Finset.sum_nonneg fun l _ => abs_nonneg _
  obtain ⟨CL, hCL⟩ : ∃ CL : ℝ, CL = (∑ l : Fin m, |mixedRatioCoeff A l|) +
      (K + 2 * ρ + 1) := ⟨_, rfl⟩
  obtain ⟨CH, hCH⟩ : ∃ CH : ℝ, CH = (∑ l : Fin m, |mixedDetuningRatioCoeff A c₀ l|) +
      (1 + |c₀|) * (K + 1) := ⟨_, rfl⟩
  obtain ⟨Cd, hCd⟩ : ∃ Cd : ℝ, Cd = 3 * (|mixedDetuningLeadCoeff A c₀| / mixedLeadCoeff A) +
      4 * ρ * (2 * CH + 9 / 2 * CL) := ⟨_, rfl⟩
  have hCL0 : 0 ≤ CL := by
    rw [hCL]
    exact add_nonneg hR0 (by linarith)
  have hCH0 : 0 ≤ CH := by
    rw [hCH]
    exact add_nonneg hD0 (mul_nonneg (by positivity) (by linarith))
  have hCd0 : 0 ≤ Cd := by
    rw [hCd]
    have : 0 ≤ |mixedDetuningLeadCoeff A c₀| / mixedLeadCoeff A := div_nonneg hAHpos.le hL.le
    nlinarith
  refine ⟨CL + CH + Cd + 1, by linarith, ?_⟩
  intro y0 y H ε B hH hH1 hε hB hΘL0 hΘH0 hδ0 hQ0 hslot hslotB hclock hclock0 hsm
  obtain ⟨Dq, hDq⟩ : ∃ Dq : ℝ, Dq = H + ε * (B + 1) := ⟨_, rfl⟩
  rw [← hDq] at hsm ⊢
  have hDq0 : 0 ≤ Dq := by
    rw [hDq]
    exact add_nonneg hH (mul_nonneg hε (by linarith))
  have hεD : ε ≤ Dq := by
    rw [hDq]
    nlinarith
  have hεBD : ε * B ≤ Dq := by
    rw [hDq]
    nlinarith
  have hHD : H ≤ Dq := by
    rw [hDq]
    nlinarith
  have hCD1 : (CL + CH + Cd + 1) * Dq ≤ 1 / 16 := hsm.trans (min_le_left _ _)
  have hCD2 : (CL + CH + Cd + 1) * Dq ≤ ρ / 4 := hsm.trans (min_le_right _ _)
  have hLD : CL * Dq ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_right (by linarith) hDq0).trans hCD1
  have hHDc : CH * Dq ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_right (by linarith) hDq0).trans hCD1
  have hdD : Cd * Dq ≤ ρ / 4 :=
    (mul_le_mul_of_nonneg_right (by linarith) hDq0).trans hCD2
  -- the ratio Θ_L moves by at most C_L Dq
  have hΘLd : ‖mixedSepThetaL X.baseData Q y - mixedSepThetaL X.baseData Q y0‖ ≤ CL * Dq := by
    have hsplit : mixedSepThetaL X.baseData Q y - mixedSepThetaL X.baseData Q y0 =
        (∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * y.1 ⟨Q + 1 + l.val, by omega⟩ -
          ∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * y0.1 ⟨Q + 1 + l.val, by omega⟩) +
        ((X.baseData.clock 0).value y.2 * y.1 ⟨Q, by omega⟩ -
          (X.baseData.clock 0).value y0.2 * y0.1 ⟨Q, by omega⟩) := by
      simp only [mixedSepThetaL]
      ring
    have h1 : ‖∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * y.1 ⟨Q + 1 + l.val, by omega⟩ -
        ∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * y0.1 ⟨Q + 1 + l.val, by omega⟩‖ ≤
        (∑ l : Fin m, |mixedRatioCoeff A l|) * H :=
      sep_sum_mul_diff_le Finset.univ (fun l : Fin m => mixedRatioCoeff A l)
        (fun l : Fin m => y.1 ⟨Q + 1 + l.val, by omega⟩)
        (fun l : Fin m => y0.1 ⟨Q + 1 + l.val, by omega⟩) (fun l _ => hslot _)
    have h2 := sep_mul_sub_mul_le ((X.baseData.clock 0).value y.2)
      ((X.baseData.clock 0).value y0.2) (y.1 ⟨Q, by omega⟩)
      (y0.1 ⟨Q, by omega⟩)
    have hpdiff : ‖(X.baseData.clock 0).value y.2 -
        (X.baseData.clock 0).value y0.2‖ ≤ ε := hclock 0
    have hp0 : ‖(X.baseData.clock 0).value y0.2‖ ≤ K := hclock0 0
    have hyQ : ‖y.1 ⟨Q, by omega⟩‖ ≤ 3 / 2 * ρ + H := by
      have h := norm_add_le (y.1 ⟨Q, by omega⟩ - y0.1 ⟨Q, by omega⟩) (y0.1 ⟨Q, by omega⟩)
      rw [sub_add_cancel] at h
      linarith [hslot ⟨Q, by omega⟩]
    have hyQd : ‖y.1 ⟨Q, by omega⟩ - y0.1 ⟨Q, by omega⟩‖ ≤ H := hslot ⟨Q, by omega⟩
    have hpm : ‖(X.baseData.clock 0).value y.2 -
        (X.baseData.clock 0).value y0.2‖ * ‖y.1 ⟨Q, by omega⟩‖ ≤
        ε * (3 / 2 * ρ + H) :=
      mul_le_mul hpdiff hyQ (norm_nonneg _) hε
    have hpm0 : ‖(X.baseData.clock 0).value y0.2‖ *
        ‖y.1 ⟨Q, by omega⟩ - y0.1 ⟨Q, by omega⟩‖ ≤ K * H :=
      mul_le_mul hp0 hyQd (norm_nonneg _) hK0
    have hsumfin : (∑ l : Fin m, |mixedRatioCoeff A l|) * H + ε * (3 / 2 * ρ + H) +
        K * H ≤ CL * Dq := by
      have e1 : ε * (3 / 2 * ρ + H) ≤ Dq * (2 * ρ + 1) :=
        mul_le_mul hεD (by linarith) (by linarith)
          hDq0
      have e2 : (∑ l : Fin m, |mixedRatioCoeff A l|) * H ≤ (∑ l : Fin m, |mixedRatioCoeff A l|) * Dq :=
        mul_le_mul_of_nonneg_left hHD hR0
      have e3 : K * H ≤ K * Dq :=
        mul_le_mul_of_nonneg_left hHD hK0
      have e4 : CL * Dq = (∑ l : Fin m, |mixedRatioCoeff A l|) * Dq +
          Dq * (2 * ρ + 1) + K * Dq := by
        rw [hCL]
        ring
      linarith
    have hfin := hsplit ▸ (norm_add_le _ _).trans (add_le_add h1 (h2.trans (add_le_add hpm hpm0)))
    linarith [hfin, hsumfin]
  -- the ratio Θ_H moves by at most C_H Dq
  have hΘHd : ‖mixedSepThetaH X.baseData c₀ Q y - mixedSepThetaH X.baseData c₀ Q y0‖ ≤ CH * Dq := by
    have hsplit : mixedSepThetaH X.baseData c₀ Q y - mixedSepThetaH X.baseData c₀ Q y0 =
        (∑ l : Fin m, (mixedDetuningRatioCoeff A c₀ l : ℂ) * y.1 ⟨Q + 2 + m + l.val, by omega⟩ -
          ∑ l : Fin m, (mixedDetuningRatioCoeff A c₀ l : ℂ) * y0.1 ⟨Q + 2 + m + l.val, by omega⟩) +
        (mixedSepDetuningOrdinary X.baseData c₀ y.2 *
            y.1 ⟨Q + 1 + m, by omega⟩ -
          mixedSepDetuningOrdinary X.baseData c₀ y0.2 *
            y0.1 ⟨Q + 1 + m, by omega⟩) := by
      simp only [mixedSepThetaH]
      ring
    have h1 : ‖∑ l : Fin m, (mixedDetuningRatioCoeff A c₀ l : ℂ) * y.1 ⟨Q + 2 + m + l.val, by omega⟩ -
        ∑ l : Fin m, (mixedDetuningRatioCoeff A c₀ l : ℂ) * y0.1 ⟨Q + 2 + m + l.val, by omega⟩‖ ≤
        (∑ l : Fin m, |mixedDetuningRatioCoeff A c₀ l|) * H :=
      sep_sum_mul_diff_le Finset.univ (fun l : Fin m => mixedDetuningRatioCoeff A c₀ l)
        (fun l : Fin m => y.1 ⟨Q + 2 + m + l.val, by omega⟩)
        (fun l : Fin m => y0.1 ⟨Q + 2 + m + l.val, by omega⟩) (fun l _ => hslot _)
    have hoy : ‖mixedSepDetuningOrdinary X.baseData c₀ y.2 - mixedSepDetuningOrdinary X.baseData c₀ y0.2‖ ≤
        (1 + |c₀|) * ε := by
      have hexp : mixedSepDetuningOrdinary X.baseData c₀ y.2 - mixedSepDetuningOrdinary X.baseData c₀ y0.2 =
          ((X.baseData.clock 1).value y.2 - (X.baseData.clock 1).value y0.2) -
            (c₀ : ℂ) * ((X.baseData.clock 0).value y.2 - (X.baseData.clock 0).value y0.2) := by
        simp only [mixedSepDetuningOrdinary]
        ring
      rw [hexp]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hclock 1
      have h0 := hclock 0
      nlinarith [abs_nonneg c₀]
    have hoy0 : ‖mixedSepDetuningOrdinary X.baseData c₀ y0.2‖ ≤ (1 + |c₀|) * K := by
      have hexp : mixedSepDetuningOrdinary X.baseData c₀ y0.2 =
          (X.baseData.clock 1).value y0.2 - (c₀ : ℂ) * (X.baseData.clock 0).value y0.2 := by
        simp only [mixedSepDetuningOrdinary]
      rw [hexp]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hclock0 1
      have h0 := hclock0 0
      nlinarith [abs_nonneg c₀]
    have hpd : ‖mixedSepDetuningOrdinary X.baseData c₀ y.2 -
        mixedSepDetuningOrdinary X.baseData c₀ y0.2‖ ≤
        (1 + |c₀|) * ε := hoy
    have hp0 : ‖mixedSepDetuningOrdinary X.baseData c₀ y0.2‖ ≤
        (1 + |c₀|) * K := hoy0
    have hyP : ε * ‖y.1 ⟨Q + 1 + m, by omega⟩‖ ≤ ε * B := hslotB _
    have hyPd : ‖y.1 ⟨Q + 1 + m, by omega⟩ - y0.1 ⟨Q + 1 + m, by omega⟩‖ ≤ H := hslot _
    have hpm : ‖mixedSepDetuningOrdinary X.baseData c₀ y.2 -
        mixedSepDetuningOrdinary X.baseData c₀ y0.2‖ *
        ‖y.1 ⟨Q + 1 + m, by omega⟩‖ ≤ (1 + |c₀|) * (ε * B) := by
      calc _ ≤ ((1 + |c₀|) * ε) * ‖y.1 ⟨Q + 1 + m, by omega⟩‖ :=
            mul_le_mul_of_nonneg_right hpd (norm_nonneg _)
        _ = (1 + |c₀|) * (ε * ‖y.1 ⟨Q + 1 + m, by omega⟩‖) := by ring
        _ ≤ (1 + |c₀|) * (ε * B) :=
            mul_le_mul_of_nonneg_left hyP (by positivity)
    have hpm0 : ‖mixedSepDetuningOrdinary X.baseData c₀ y0.2‖ *
        ‖y.1 ⟨Q + 1 + m, by omega⟩ - y0.1 ⟨Q + 1 + m, by omega⟩‖ ≤
        (1 + |c₀|) * K * H :=
      mul_le_mul hp0 hyPd (norm_nonneg _) (by positivity)
    have hsumfin : (∑ l : Fin m, |mixedDetuningRatioCoeff A c₀ l|) * H +
        (1 + |c₀|) * (ε * B) +
        (1 + |c₀|) * K * H ≤ CH * Dq := by
      have e1 : (1 + |c₀|) * (ε * B) ≤
          (1 + |c₀|) * Dq :=
        mul_le_mul_of_nonneg_left hεBD (by positivity)
      have e2 : (∑ l : Fin m, |mixedDetuningRatioCoeff A c₀ l|) * H ≤
          (∑ l : Fin m, |mixedDetuningRatioCoeff A c₀ l|) * Dq :=
        mul_le_mul_of_nonneg_left hHD hD0
      have e3 : (1 + |c₀|) * K * H ≤
          (1 + |c₀|) * K * Dq :=
        mul_le_mul_of_nonneg_left hHD (by positivity)
      have e4 : CH * Dq = (∑ l : Fin m, |mixedDetuningRatioCoeff A c₀ l|) * Dq +
          (1 + |c₀|) * Dq +
          (1 + |c₀|) * K * Dq := by
        rw [hCH]
        ring
      linarith [e1, e2, e3, e4]
    have h2 := sep_mul_sub_mul_le (mixedSepDetuningOrdinary X.baseData c₀ y.2) (mixedSepDetuningOrdinary X.baseData c₀ y0.2) (y.1 ⟨Q + 1 + m, by omega⟩) (y0.1 ⟨Q + 1 + m, by omega⟩)
    have hfin := (norm_add_le _ _).trans (add_le_add h1 (h2.trans (add_le_add hpm hpm0)))
    rw [hsplit]
    linarith [hfin, hsumfin]
  -- the factors 1 + Θ and their inverses
  have hΘLy : ‖mixedSepThetaL X.baseData Q y‖ ≤ 7 / 16 := by
    have := norm_sub_norm_le (mixedSepThetaL X.baseData Q y) (mixedSepThetaL X.baseData Q y0)
    linarith [hΘLd, hLD, hΘL0]
  have hΘHy : ‖mixedSepThetaH X.baseData c₀ Q y‖ ≤ 7 / 16 := by
    have := norm_sub_norm_le (mixedSepThetaH X.baseData c₀ Q y) (mixedSepThetaH X.baseData c₀ Q y0)
    linarith [hΘHd, hHDc, hΘH0]
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = 1 + mixedSepThetaL X.baseData Q y := ⟨_, rfl⟩
  obtain ⟨a0, ha0⟩ : ∃ a0 : ℂ, a0 = 1 + mixedSepThetaL X.baseData Q y0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b = 1 + mixedSepThetaH X.baseData c₀ Q y := ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ b0 : ℂ, b0 = 1 + mixedSepThetaH X.baseData c₀ Q y0 := ⟨_, rfl⟩
  have haN : 9 / 16 ≤ ‖a‖ := by
    rw [ha]
    linarith [(sep_one_add_norm_bounds (mixedSepThetaL X.baseData Q y)).1]
  have ha0N1 : ‖a0‖ ≤ 11 / 8 := by
    rw [ha0]
    linarith [(sep_one_add_norm_bounds (mixedSepThetaL X.baseData Q y0)).2]
  have ha0N2 : 5 / 8 ≤ ‖a0‖ := by
    rw [ha0]
    linarith [(sep_one_add_norm_bounds (mixedSepThetaL X.baseData Q y0)).1]
  have hbN1 : ‖b‖ ≤ 3 / 2 := by
    rw [hb]
    linarith [(sep_one_add_norm_bounds (mixedSepThetaH X.baseData c₀ Q y)).2]
  have hb0N1 : ‖b0‖ ≤ 11 / 8 := by
    rw [hb0]
    linarith [(sep_one_add_norm_bounds (mixedSepThetaH X.baseData c₀ Q y0)).2]
  have hb0N2 : 5 / 8 ≤ ‖b0‖ := by
    rw [hb0]
    linarith [(sep_one_add_norm_bounds (mixedSepThetaH X.baseData c₀ Q y0)).1]
  have ha0pos : 0 < ‖a0‖ := by linarith
  have haPos : 0 < ‖a‖ := by linarith
  have hainv : ‖a⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    nlinarith [inv_mul_cancel₀ haPos.ne', inv_nonneg.2 haPos.le]
  have ha0inv : 2 / 3 ≤ ‖a0⁻¹‖ := by
    rw [norm_inv]
    nlinarith [inv_mul_cancel₀ ha0pos.ne', inv_nonneg.2 ha0pos.le]
  have hb0a0 : 2 / 5 ≤ ‖b0 * a0⁻¹‖ := by
    rw [norm_mul]
    have := mul_le_mul hb0N2 ha0inv (by norm_num) (by linarith)
    linarith
  -- the detuning factor
  obtain ⟨Kd, hKd⟩ : ∃ Kd : ℂ, Kd = (mixedDetuningLeadCoeff A c₀ : ℂ) / (mixedLeadCoeff A : ℂ) :=
    ⟨_, rfl⟩
  have hKdN : ‖Kd‖ = |mixedDetuningLeadCoeff A c₀| / mixedLeadCoeff A := by
    rw [hKd, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hL.le]
  have hδy : mixedSepDelta X.baseData c₀ Q y = (Kd * y.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩) *
      (b * a⁻¹) := by
    rw [hKd, ha, hb]
    unfold mixedSepDelta
    ring
  have hδy0 : mixedSepDelta X.baseData c₀ Q y0 = (Kd * y0.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩) *
      (b0 * a0⁻¹) := by
    rw [hKd, ha0, hb0]
    unfold mixedSepDelta
    ring
  have hKu0 : ‖Kd * y0.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩‖ ≤ 4 * ρ := by
    have h1 : ‖mixedSepDelta X.baseData c₀ Q y0‖ = ‖Kd * y0.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩‖ *
        ‖b0 * a0⁻¹‖ := by
      rw [hδy0, norm_mul]
    have h2 : ‖Kd * y0.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩‖ * (2 / 5) ≤
        ‖Kd * y0.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩‖ * ‖b0 * a0⁻¹‖ :=
      mul_le_mul_of_nonneg_left hb0a0 (norm_nonneg _)
    linarith
  have hKuD : ‖Kd * y.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩ -
      Kd * y0.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩‖ ≤
      |mixedDetuningLeadCoeff A c₀| / mixedLeadCoeff A * H := by
    rw [← mul_sub, norm_mul, hKdN]
    exact mul_le_mul_of_nonneg_left (hslot _) (div_nonneg hAHpos.le hL.le)
  have hΘHy' : ‖b - b0‖ ≤ CH * Dq := by
    have hbd : b - b0 = mixedSepThetaH X.baseData c₀ Q y - mixedSepThetaH X.baseData c₀ Q y0 := by
      rw [hb, hb0]
      ring
    rw [hbd]
    exact hΘHd
  have hΘLy' : ‖a - a0‖ ≤ CL * Dq := by
    have had : a - a0 = mixedSepThetaL X.baseData Q y - mixedSepThetaL X.baseData Q y0 := by
      rw [ha, ha0]
      ring
    rw [had]
    exact hΘLd
  have hainvd : ‖a⁻¹ - a0⁻¹‖ ≤ 3 * (CL * Dq) := by
    have h1 := sep_inv_sub_inv_le a a0 (α := 9 / 16) (α0 := 5 / 8) (by norm_num) (by norm_num) haN ha0N2
    have h2 : ‖a - a0‖ / (9 / 16 * (5 / 8)) ≤ 3 * (CL * Dq) := by
      rw [div_le_iff₀ (by norm_num)]
      nlinarith [hΘLy', norm_nonneg (a - a0)]
    exact h1.trans h2
  have hdiffab : ‖b * a⁻¹ - b0 * a0⁻¹‖ ≤ 2 * (CH * Dq) + 9 / 2 * (CL * Dq) := by
    have h := sep_mul_sub_mul_le b b0 a⁻¹ a0⁻¹
    have e1 : ‖b - b0‖ * ‖a⁻¹‖ ≤ CH * Dq * 2 :=
      mul_le_mul hΘHy' hainv (norm_nonneg _) (by positivity)
    have e2 : ‖b0‖ * ‖a⁻¹ - a0⁻¹‖ ≤ 11 / 8 * (3 * (CL * Dq)) :=
      mul_le_mul hb0N1 hainvd (norm_nonneg _) (by norm_num)
    nlinarith [h, e1, e2]
  have hδdiff : ‖mixedSepDelta X.baseData c₀ Q y - mixedSepDelta X.baseData c₀ Q y0‖ ≤ Cd * Dq := by
    rw [hδy, hδy0]
    have h := sep_mul_sub_mul_le (Kd * y.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩)
      (Kd * y0.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩) (b * a⁻¹) (b0 * a0⁻¹)
    have hba : ‖b * a⁻¹‖ ≤ 3 := by
      rw [norm_mul]
      nlinarith [norm_nonneg a⁻¹, norm_nonneg b]
    have e1 : ‖Kd * y.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩ -
        Kd * y0.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩‖ * ‖b * a⁻¹‖ ≤
        |mixedDetuningLeadCoeff A c₀| / mixedLeadCoeff A * H * 3 :=
      mul_le_mul hKuD hba (norm_nonneg _) (by positivity)
    have e2 : ‖Kd * y0.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩‖ *
        ‖b * a⁻¹ - b0 * a0⁻¹‖ ≤ 4 * ρ * (2 * (CH * Dq) + 9 / 2 * (CL * Dq)) :=
      mul_le_mul hKu0 hdiffab (norm_nonneg _) (by positivity)
    have e3 : |mixedDetuningLeadCoeff A c₀| / mixedLeadCoeff A * H * 3 ≤
        |mixedDetuningLeadCoeff A c₀| / mixedLeadCoeff A * Dq * 3 := by
      have : 0 ≤ |mixedDetuningLeadCoeff A c₀| / mixedLeadCoeff A := div_nonneg hAHpos.le hL.le
      nlinarith [hHD, this]
    have e4 : Cd * Dq = |mixedDetuningLeadCoeff A c₀| / mixedLeadCoeff A * Dq * 3 +
        4 * ρ * (2 * (CH * Dq) + 9 / 2 * (CL * Dq)) := by
      rw [hCd]
      ring
    linarith [h, e1, e2, e3, e4]
  refine ⟨?_, ?_, ?_⟩
  · exact hΘLd.trans (mul_le_mul_of_nonneg_right (by linarith) hDq0)
  · exact hΘHd.trans (mul_le_mul_of_nonneg_right (by linarith) hDq0)
  · exact hδdiff.trans (mul_le_mul_of_nonneg_right (by linarith) hDq0)

private theorem sep_detuningCoeff_zero_before_lead
    (X : MixedSeparatedChart G c₀ word A) (l : Fin m)
    (hl : l ≤ mixedLeadNode A) : mixedDetuningCoeff A c₀ l = 0 := by
  classical
  by_contra hne
  have hmem : l ∈ Finset.univ.filter (fun j : Fin m => mixedDetuningCoeff A c₀ j ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  have hmin : (Finset.univ.filter (fun j : Fin m => mixedDetuningCoeff A c₀ j ≠ 0)).min ≤ l :=
    Finset.min_le hmem
  have hdet : mixedLeadNode A < mixedDetuningNode A c₀ := X.detuning_lead
  change (Finset.univ.filter (fun j : Fin m => mixedDetuningCoeff A c₀ j ≠ 0)).min ≤ l at hmin
  cases hlead : leadIndex (mixedDetuningCoeff A c₀) with
  | top =>
      have hnode : mixedDetuningNode A c₀ = mixedLeadNode A := by
        unfold mixedDetuningNode
        rw [hlead]
        rfl
      rw [hnode] at hdet
      exact (lt_irrefl _) hdet
  | coe j =>
      have hnode : mixedDetuningNode A c₀ = j := by
        unfold mixedDetuningNode
        rw [hlead]
        rfl
      have hlt : mixedLeadNode A < j := by rw [hnode] at hdet; exact hdet
      change leadIndex (mixedDetuningCoeff A c₀) ≤ (l : WithTop (Fin m)) at hmin
      rw [hlead] at hmin
      have hjl : j ≤ l := WithTop.coe_le_coe.mp hmin
      exact (not_lt_of_ge (le_trans hjl hl)) hlt

private theorem sep_mixedLeadClockCoeff (A : PrimitiveFlagMap (.mixed S C) D) :
    clockCoefficients (A.clockExpression 0) (mixedLeadNode A) = mixedLeadCoeff A := by
  unfold mixedLeadCoeff mixedPrimary
  change clockCoefficients (A.clockExpression 0) (mixedLeadNode A) =
    clockCoefficients (.primary (mixed_first_clock_primary A).choose) (mixedLeadNode A)
  exact congrArg (fun e => clockCoefficients e (mixedLeadNode A))
    (mixed_first_clock_primary A).choose_spec

private theorem sep_mixedSepExponent_clock_at_lead (X : MixedSeparatedChart G c₀ word A)
    (ν : ℝ) (Q : ℕ) (dec : Fin Q → ℚ × ℕ × ℕ) (t : Fin (Q + 2 * m + 2))
    (ht : t.val < Q) :
    mixedSepExponent A c₀ ν Q dec t (mixedLeadNode A) = ν * mixedLeadCoeff A := by
  have hFi : F.coefficient (mixedLeadNode A) (mixedLeadNode A) = 0 := F.triangular _ _ le_rfl
  have hFip : F.coefficient (mixedDetuningNode A c₀) (mixedLeadNode A) = 0 :=
    F.triangular _ _ (by have := X.detuning_lead; omega)
  have hdet := sep_detuningCoeff_zero_before_lead X (mixedLeadNode A) le_rfl
  have hclock := sep_mixedLeadClockCoeff A
  by_cases hν : ν = 0
  · simp [mixedSepExponent, ht, hν, hFi]
  · simp [mixedSepExponent, ht, hν, hFi, hFip, hdet, hclock]

/-- The clock slots of a separated presentation below the `Q`-th slot vanish at every point after the leading
node: their factors vanish at charge zero, and at positive charge their exponents have the leading coordinate
`ν c_L ≠ 0`. -/
private theorem sep_pointAt_clockSlot (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ)
    (hl : (mixedLeadNode A).val < j) (x : ComplexSpace (n + k))
    (t : Fin (X.baseRooms.size ν + 2 * m + 2)) (ht : t.val < X.baseRooms.size ν) :
    ((X.baseRooms.presentation ν hν).pointAt j x).1 t = 0 := by
  classical
  by_cases hν0 : ν = 0
  · by_cases hearly : (X.baseRooms.presentation ν hν).Early j t
    · simp [FlagPresentation.pointAt, hearly]
    · have hfac : (X.baseRooms.presentation ν hν).factor t (complexOrdinaryPart x) = 0 := by
        change mixedSepFactor X.baseData c₀ ν (X.baseRooms.size ν) (X.baseRooms.dec ν) t
          (complexOrdinaryPart x) = 0
        simp only [mixedSepFactor, dif_pos ht, if_pos hν0]
      simp [FlagPresentation.pointAt, FlagPresentation.argument, hearly, hfac]
  · have hνpos : 0 < ν := lt_of_le_of_ne hν (Ne.symm hν0)
    have hne : mixedSepExponent A c₀ ν (X.baseRooms.size ν) (X.baseRooms.dec ν) t (mixedLeadNode A) ≠ 0 := by
      rw [sep_mixedSepExponent_clock_at_lead X ν (X.baseRooms.size ν) (X.baseRooms.dec ν) t ht]
      exact ne_of_gt (mul_pos hνpos (mixedLeadCoeff_pos A))
    have hearly : (X.baseRooms.presentation ν hν).Early j t := by
      change flagFirstIndex (mixedSepExponent A c₀ ν (X.baseRooms.size ν) (X.baseRooms.dec ν) t) < j
      exact (sep_flagFirstIndex_le_of_ne_zero (mixedLeadNode A) hne).trans_lt hl
    simp [FlagPresentation.pointAt, hearly]


private def sepTaylorSliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem sepTaylorSliceDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    sepTaylorSliceDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [sepTaylorSliceDirs]

private theorem sepTaylorSliceDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (sepTaylorSliceDirs (n := n) (i :: w)) = sepTaylorSliceDirs w := by
  funext r
  change sepTaylorSliceDirs (n := n) (i :: w) r.succ = sepTaylorSliceDirs (n := n) w r
  simp [sepTaylorSliceDirs]

private theorem sepTaylor_profileJet_slice_eq_iterated {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    Elimination.complexProfileJet word (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ word.length v (X, c) (sepTaylorSliceDirs word) := by
  induction word generalizing X with
  | nil =>
      simp [Elimination.complexProfileJet, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
      have hopen : IsOpen {Z : ComplexSpace p | (Z, c) ∈ room} :=
        hroom.preimage (Continuous.prodMk continuous_id continuous_const)
      have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) v (X, c) :=
        (hv (X, c) hX).contDiffAt
      have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length v) (X, c) :=
        hAt.differentiableAt_iteratedFDeriv
          (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
      have hev : Elimination.complexProfileJet rest (fun Z => v (Z, c)) =ᶠ[nhds X]
          fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (sepTaylorSliceDirs rest) := by
        filter_upwards [hopen.mem_nhds hX] with Z hZ
        exact ih hZ
      rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons,
        Hilbert16.AdditivePrimitives.coordDeriv, hev.fderiv_eq]
      let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
        fun y => iteratedFDeriv ℂ rest.length v y (sepTaylorSliceDirs rest)
      have hg : DifferentiableAt ℂ g (X, c) :=
        hdiff.continuousMultilinear_apply_const (sepTaylorSliceDirs rest)
      have hincl : DifferentiableAt ℂ (fun Z : ComplexSpace p => (Z, c)) X := by
        have heq : (fun Z : ComplexSpace p => (Z, c)) =
            fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
              ((0 : ComplexSpace p), c) := by
          funext Z
          ext <;> simp [ContinuousLinearMap.inl_apply]
        rw [heq]
        exact ((ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).differentiableAt).add
          (differentiableAt_const _)
      have hmap : fderiv ℂ (fun Z : ComplexSpace p => (Z, c)) X =
          ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) := by
        have heq : (fun Z : ComplexSpace p => (Z, c)) =
            fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
              ((0 : ComplexSpace p), c) := by
          funext Z
          ext <;> simp [ContinuousLinearMap.inl_apply]
        rw [heq, fderiv_add_const]
        exact (ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).hasFDerivAt.fderiv
      have hchain : fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
          fderiv ℂ g (X, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
        have hcomp := fderiv_comp (x := X) hg hincl
        rw [show (fun Z => g (Z, c)) = g ∘ fun Z => (Z, c) by rfl, hcomp]
        simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
      have hsucc :=
        hdiff.iteratedFDeriv_succ_apply_left' (m := sepTaylorSliceDirs (n := n) (i :: rest))
      rw [sepTaylorSliceDirs_cons_zero, sepTaylorSliceDirs_cons_tail] at hsucc
      dsimp only [g] at hchain
      rw [hchain]
      exact hsucc.symm

private theorem sepSmallTaylorCoeff_eq_profileJet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      Elimination.complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  rw [smallTaylorCoeff, ← hyeta]
  have h := sepTaylor_profileJet_slice_eq_iterated hroom hv y.2 (multiIndexList β)
    (hyeta.symm ▸ hy)
  unfold sepTaylorSliceDirs at h
  rw [← h]

private theorem sepSmallTaylorCoeff_norm_le {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y₀ : (Fin p → ℂ) × ComplexSpace n} {ρ M : ℝ} (hρ : 0 < ρ)
    (hpoly : ∀ y : (Fin p → ℂ) × ComplexSpace n, y.2 = y₀.2 →
      (∀ t, ‖y.1 t - y₀.1 t‖ ≤ ρ) → y ∈ room ∧ ‖v y‖ ≤ M)
    (β : Fin p → ℕ) :
    ‖smallTaylorCoeff v y₀ β‖ ≤ M * ρ⁻¹ ^ (∑ t, β t) := by
  have hy₀ : y₀ ∈ room ∧ ‖v y₀‖ ≤ M := by
    apply hpoly y₀ rfl
    intro t
    simpa using hρ.le
  let g : ComplexSpace p → ℂ := fun X => v (X, y₀.2)
  let U : Set (ComplexSpace p) := {X | (X, y₀.2) ∈ room}
  have hUopen : IsOpen U := hroom.preimage (Continuous.prodMk continuous_id continuous_const)
  have hg : AnalyticOnNhd ℂ g U := by
    intro X hX
    exact (hv (X, y₀.2) hX).comp₂ analyticAt_id analyticAt_const
  have hUp : ∀ Y : ComplexSpace p, (∀ i, ‖Y i - y₀.1 i‖ ≤ ρ) → Y ∈ U := by
    intro Y hY
    exact (hpoly (Y, y₀.2) rfl hY).1
  have hMp : ∀ Y : ComplexSpace p, (∀ i, ‖Y i - y₀.1 i‖ ≤ ρ) → ‖g Y‖ ≤ M := by
    intro Y hY
    exact (hpoly (Y, y₀.2) rfl hY).2
  have hjet := Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le
    (c := y₀.1) (r := fun _ : Fin p => ρ) hg (fun _ => hρ) hUp hMp β
  have hpow : (∏ i, ρ ^ β i)⁻¹ = ρ⁻¹ ^ ∑ i, β i := by
    rw [Finset.prod_pow_eq_pow_sum, inv_pow]
  rw [sepSmallTaylorCoeff_eq_profileJet hroom hv hy₀.1 β]
  simpa [g, hpow, multiIndexList] using hjet

set_option maxHeartbeats 4000000 in
/-- The small Taylor coefficients of the separated charge value are bounded at points whose clock slots vanish and
whose Θ-ratios, detuning factor and `h₀` slot are bounded as in the wide room, uniformly in the point. -/
private theorem sep_smallTaylorCoeff_bound (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (β : Fin (X.baseRooms.size ν + 2 * m + 2) → ℕ) :
    ∃ M : ℝ, ∀ y : (Fin (X.baseRooms.size ν + 2 * m + 2) → ℂ) × ComplexSpace n,
      y.2 ∈ X.baseData.ordinaryDomain → y.2 ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * X.radius) →
      (mixedComplexLayout C (fun i => (X.baseData.bounded i).value y.2)).2 ∈
        mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
          (2 * (mixedTreeSize G).parameterRadius) →
      (∀ t : Fin (X.baseRooms.size ν + 2 * m + 2), t.val < X.baseRooms.size ν → y.1 t = 0) →
      ‖mixedSepThetaL X.baseData (X.baseRooms.size ν) y‖ ≤ 3 / 8 →
      ‖mixedSepThetaH X.baseData c₀ (X.baseRooms.size ν) y‖ ≤ 3 / 8 →
      ‖y.1 ⟨X.baseRooms.size ν, by omega⟩‖ ≤ 3 / 2 * X.baseRooms.radius ν →
      ‖mixedSepDelta X.baseData c₀ (X.baseRooms.size ν) y‖ ≤ 3 / 2 * X.baseRooms.radius ν →
      ‖smallTaylorCoeff (X.baseRooms.presentation ν hν).value y β‖ ≤ M := by
  classical
  obtain ⟨K₀, hK₀⟩ := sep_clock_bound X
  obtain ⟨M₀, hM₀⟩ := X.baseRooms.wide_bounded ν hν
  have hρ : 0 < X.baseRooms.radius ν := X.baseRooms.radius_pos ν
  obtain ⟨C, hC0, hmot⟩ := sep_theta_delta_motion X (X.baseRooms.size ν) (X.baseRooms.radius ν) |K₀|
    hρ (abs_nonneg K₀)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min (min (1 / 2) (X.baseRooms.radius ν / 4))
      (min (1 / 16 / (C + 1)) (min (1 / 16) (X.baseRooms.radius ν / 4) / (C + 1))) := ⟨_, rfl⟩
  have hC1 : 0 < C + 1 := by linarith
  have hr0 : 0 < r := by
    rw [hr]
    refine lt_min (lt_min (by norm_num) (by linarith)) (lt_min (div_pos (by norm_num) hC1)
      (div_pos (lt_min (by norm_num) (by linarith)) hC1))
  have hrhalf : r ≤ 1 / 2 := by
    rw [hr]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hrρ : r ≤ X.baseRooms.radius ν / 4 := by
    rw [hr]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hr16 : r * (C + 1) ≤ 1 / 16 := by
    have : r ≤ 1 / 16 / (C + 1) := by
      rw [hr]
      exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hC1] at this
    linarith
  have hrρC : r * (C + 1) ≤ X.baseRooms.radius ν / 4 := by
    have : r ≤ min (1 / 16) (X.baseRooms.radius ν / 4) / (C + 1) := by
      rw [hr]
      exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hC1] at this
    have h2 := min_le_right (1 / 16 : ℝ) (X.baseRooms.radius ν / 4)
    linarith
  have hCr : C * r ≤ min (1 / 16) (X.baseRooms.radius ν / 4) :=
    le_min (by nlinarith) (by nlinarith)
  refine ⟨max M₀ 0 * r⁻¹ ^ (∑ t, β t), ?_⟩
  intro y hyOrd hyBall hyBox hyZero hΘL hΘH hQ hδ
  have hKb : ∀ i : Fin 2, ‖(X.baseData.clock i).value y.2‖ ≤ |K₀| := fun i =>
    (hK₀ y.2 hyBall i).trans (le_abs_self _)
  have hpoly : ∀ z : (Fin (X.baseRooms.size ν + 2 * m + 2) → ℂ) × ComplexSpace n, z.2 = y.2 →
      (∀ t, ‖z.1 t - y.1 t‖ ≤ r) →
      z ∈ mixedSepWideRoom G X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.radius ν) ∧
        ‖(X.baseRooms.presentation ν hν).value z‖ ≤ max M₀ 0 := by
    intro z hz hzd
    have hclk : ∀ i : Fin 2, ‖(X.baseData.clock i).value z.2 - (X.baseData.clock i).value y.2‖ ≤ 0 := by
      intro i
      rw [hz, sub_self, norm_zero]
    have hslotε : ∀ t, (0 : ℝ) * ‖z.1 t‖ ≤ 0 * 0 := fun t => by simp
    obtain ⟨hL, hH, hd⟩ := hmot y z r 0 0 hr0.le (hrhalf.trans (by norm_num)) le_rfl le_rfl hΘL hΘH hδ hQ
      hzd hslotε (fun i => by simpa [hz] using hclk i) hKb
      (by
        have h1 : r + 0 * (0 + 1) = r := by ring
        rw [h1]
        exact hCr)
    have hzQ : ‖z.1 ⟨X.baseRooms.size ν, by omega⟩ - y.1 ⟨X.baseRooms.size ν, by omega⟩‖ ≤ r := hzd _
    have hzQn : ‖z.1 ⟨X.baseRooms.size ν, by omega⟩‖ ≤ 3 / 2 * X.baseRooms.radius ν + r := by
      have h := norm_add_le (z.1 ⟨X.baseRooms.size ν, by omega⟩ - y.1 ⟨X.baseRooms.size ν, by omega⟩)
        (y.1 ⟨X.baseRooms.size ν, by omega⟩)
      rw [sub_add_cancel] at h
      linarith
    have hΘLz : ‖mixedSepThetaL X.baseData (X.baseRooms.size ν) z‖ < 1 / 2 := by
      have := norm_sub_norm_le (mixedSepThetaL X.baseData (X.baseRooms.size ν) z)
        (mixedSepThetaL X.baseData (X.baseRooms.size ν) y)
      have h3 : C * (r + 0 * (0 + 1)) ≤ 1 / 16 := by
        have h1 : r + 0 * (0 + 1) = r := by ring
        rw [h1]
        nlinarith
      simp only [zero_mul, add_zero, mul_one] at hL h3
      linarith
    have hΘHz : ‖mixedSepThetaH X.baseData c₀ (X.baseRooms.size ν) z‖ < 1 / 2 := by
      have := norm_sub_norm_le (mixedSepThetaH X.baseData c₀ (X.baseRooms.size ν) z)
        (mixedSepThetaH X.baseData c₀ (X.baseRooms.size ν) y)
      have h3 : C * (r + 0 * (0 + 1)) ≤ 1 / 16 := by
        have h1 : r + 0 * (0 + 1) = r := by ring
        rw [h1]
        nlinarith
      simp only [zero_mul, add_zero, mul_one] at hH h3
      linarith
    have hδz : ‖mixedSepDelta X.baseData c₀ (X.baseRooms.size ν) z‖ < 2 * X.baseRooms.radius ν := by
      have := norm_sub_norm_le (mixedSepDelta X.baseData c₀ (X.baseRooms.size ν) z)
        (mixedSepDelta X.baseData c₀ (X.baseRooms.size ν) y)
      have h3 : C * (r + 0 * (0 + 1)) ≤ X.baseRooms.radius ν / 4 := by
        have h1 : r + 0 * (0 + 1) = r := by ring
        rw [h1]
        nlinarith
      simp only [zero_mul, add_zero, mul_one] at hd h3
      linarith
    have hQz : ‖z.1 ⟨X.baseRooms.size ν, by omega⟩‖ < 2 * X.baseRooms.radius ν := by
      linarith [hzQn, hrρ]
    have hwide : z ∈ mixedSepWideRoom G X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.radius ν) := by
      refine ⟨?_, ?_, hΘLz, hΘHz, hδz, hQz⟩
      · rw [hz]
        exact hyOrd
      · rw [hz]
        exact hyBox
    have hslots : ∀ t : Fin (X.baseRooms.size ν + 2 * m + 2), t.val < X.baseRooms.size ν → ‖z.1 t‖ ≤ 1 := by
      intro t ht
      have h := norm_add_le (z.1 t - y.1 t) (y.1 t)
      rw [sub_add_cancel] at h
      have hyt : ‖y.1 t‖ = 0 := by rw [hyZero t ht, norm_zero]
      have := hzd t
      linarith [hrhalf]
    have hvalue := hM₀ z hwide hslots
    exact ⟨hwide, hvalue.trans (le_max_left _ _)⟩
  exact sepSmallTaylorCoeff_norm_le (room := mixedSepWideRoom G X.baseData c₀ (X.baseRooms.size ν)
    (X.baseRooms.radius ν)) (X.baseRooms.wide_open ν) (X.baseRooms.wide_analytic ν hν) hr0 hpoly β

/- Proof sketch (larger; mirror the proof of `mixedPrefix_ball`, PrefixBall.lean, line by line). Pieces to state first (as
Pending/MixedLatePointMotion, MixedPointAtMotion, MixedTaylorBound for the separated presentation): factor bound on the inner chart
ball (`exists_bound_of_ball_inside` for `mixedSepFactor`), motion of the chart data (`MixedChargeChart.point_motion` of
`X.toChargeChart`, plus the factors), motion of the evaluation point (`Θ_L`, `Θ_H`, `δ`, `h₀` move by `ε κ₁ e^{c₁ s}`), Taylor bounds
of the separated value on points with vanishing clock slots and `|Θ_L|, |Θ_H| ≤ 3/8`, `|δ|, |h₀| ≤ 3/2 ρ` (polydisc in the wide room,
`X.baseRooms.wide_bounded`), vanishing clock slots after the leading node (`mixedPointAt_clockSlot`-type). Then the same constants
`ε₀ := min 1 (min μ (min (1/(8κ₁)) (ρν/(2κ₁))))`, the facts on the ball, `extract_eq_sum`, `norm_flagShiftFrom_le`. -/
set_option maxHeartbeats 4000000 in
/-- After the leading node, the extraction of a separated charge presentation is holomorphic and bounded by `M exp (c s)`
on complex balls of radius `ε₀ exp (-c s) (C₀ W)^{-(m+1)}` about every point of its extraction domain whose scales from node
`j` on are bounded by `W ≥ 1` and have real parts of modulus at most `s`: as `mixedPrefix_ball` (PrefixBall.lean), with the
motion of the chart data, of `Θ_L`, `Θ_H`, `δ` and `h₀` at the evaluation point, the Taylor bounds of the separated value on the
wide room and the shift bounds. Source: `08-mixed.tex:468–517,1138–1225`. -/
theorem MixedSeparatedChart.prefix_ball (X : MixedSeparatedChart G c₀ word A) :
    ∀ (j : Fin m) (α : Space j.val), (mixedLeadNode A).val < j.val → ∀ hν : 0 ≤ mixedLeadCharge A α,
    ∃ C₀ ε₀ M c : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧ ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
      ∀ x₀ ∈ ((X.baseRooms.presentation _ hν).restrictBall X.radius X.radius_pos).extractDomain j.val,
        (∀ l, j ≤ l → ‖flagScales X.baseExtension x₀ l‖ ≤ W) →
        (∀ l, j ≤ l → |(flagScales X.baseExtension x₀ l).re| ≤ s) →
        AnalyticOnNhd ℂ ((X.baseRooms.presentation _ hν).extract j.val j.isLt.le α)
          (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ∧
        ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
          ‖(X.baseRooms.presentation _ hν).extract j.val j.isLt.le α x‖ ≤ M * Real.exp (c * s) := by
  classical
  intro j α hl hν
  set ν := mixedLeadCharge A α with hνdef
  set Q := X.baseRooms.size ν with hQdef
  set dec := X.baseRooms.dec ν with hdecdef
  set ρ := X.baseRooms.radius ν with hρdef
  have hρ : 0 < ρ := X.baseRooms.radius_pos ν
  set Pr := X.baseRooms.presentation ν hν with hPrdef
  let Pw : FlagPresentation X.baseExtension :=
    { Pr with
      room := mixedSepWideRoom G X.baseData c₀ Q ρ
      room_open := X.baseRooms.wide_open ν
      analytic := X.baseRooms.wide_analytic ν hν }
  have hj : j.val ≤ m := j.isLt.le
  have hQlt : Q < Pr.count := by
    show Q < Q + 2 * m + 2
    omega
  obtain ⟨K₀, hK₀⟩ := sep_clock_bound X
  obtain ⟨K₁, hK₁⟩ := sep_factor_bound X ν
  set K₁' := max 1 K₁ with hK₁'def
  have hK₁'1 : 1 ≤ K₁' := le_max_left _ _
  have hK₁K : K₁ ≤ K₁' := le_max_right _ _
  obtain ⟨C₀, hC₀, hmot⟩ := sep_point_motion X ν Q dec
  obtain ⟨c₁, κ₁, hc₁, hκ₁, hθ⟩ := sep_pointAt_slot_motion X ν hν j.val K₁' |K₀|
  have hfin := Pr.matches_finite j.val hj α
  choose Mb hMb using fun β => sep_smallTaylorCoeff_bound X ν hν β
  obtain ⟨CΘ, hCΘ0, hΘ⟩ := sep_theta_delta_motion X Q ρ |K₀| hρ (abs_nonneg K₀)
  -- the exponents and the constants of the Taylor coefficients
  set nν : Fin (Q + 2 * m + 2) → ℝ := fun t => ∑ l, |mixedSepExponent A c₀ ν Q dec t l| with hnν
  have hnν0 : ∀ t, 0 ≤ nν t := fun t => Finset.sum_nonneg fun l _ => abs_nonneg _
  set cβ : (Fin (Q + 2 * m + 2) → ℕ) → ℝ := fun β => ∑ t, (β t : ℝ) * nν t with hcβ
  have hcβ0 : ∀ β, 0 ≤ cβ β := fun β =>
    Finset.sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (hnν0 t)
  set c := c₁ + ∑ β ∈ hfin.toFinset, cβ β with hc
  have hc0 : 0 ≤ c := add_nonneg hc₁ (Finset.sum_nonneg fun β _ => hcβ0 β)
  have hc₁c : c₁ ≤ c := le_add_of_nonneg_right (Finset.sum_nonneg fun β _ => hcβ0 β)
  have hcβc : ∀ β ∈ hfin.toFinset, cβ β ≤ c := fun β hβ =>
    (Finset.single_le_sum (fun β _ => hcβ0 β) hβ).trans (le_add_of_nonneg_left hc₁)
  set M := ∑ β ∈ hfin.toFinset, |Mb β| * K₁' ^ (∑ t, β t) * Real.exp c with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun β _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) _)) (Real.exp_pos _).le
  -- the ball and the constant of the evaluation point
  set B := mixedTreeSize G with hB
  set μ := min B.amplitude (min B.inputRadius B.parameterRadius) / 2 with hμ
  have hμ0 : 0 < μ := by
    have := B.amplitude_positive
    have := B.input_positive
    have := B.parameter_positive
    simp only [hμ]
    positivity
  set Λ : ℝ := κ₁ + K₁' * Real.exp 1 + 1 with hΛ
  have hΛ0 : 0 < Λ := by
    have := Real.exp_pos 1
    rw [hΛ]
    nlinarith
  set m0 : ℝ := min (1 / 16) (ρ / 4) with hm0
  have hm00 : 0 < m0 := lt_min (by norm_num) (by linarith)
  set ε₀ : ℝ := min 1 (min μ (min (1 / (8 * κ₁)) (min (ρ / (4 * κ₁)) (m0 / (CΘ * Λ + 1))))) with hε₀
  have hε₀0 : 0 < ε₀ := by
    rw [hε₀]
    exact lt_min one_pos (lt_min hμ0 (lt_min (by positivity) (lt_min (by positivity)
      (div_pos hm00 (by nlinarith)))))
  have hε₀1 : ε₀ ≤ 1 := min_le_left _ _
  have hμa : μ ≤ B.amplitude / 2 := by
    simp only [hμ]
    linarith [min_le_left B.amplitude (min B.inputRadius B.parameterRadius)]
  have hμi : μ ≤ B.inputRadius / 2 := by
    simp only [hμ]
    linarith [min_le_right B.amplitude (min B.inputRadius B.parameterRadius),
      min_le_left B.inputRadius B.parameterRadius]
  have hμp : μ ≤ B.parameterRadius / 2 := by
    simp only [hμ]
    linarith [min_le_right B.amplitude (min B.inputRadius B.parameterRadius),
      min_le_right B.inputRadius B.parameterRadius]
  have hε₀μ : ε₀ ≤ μ := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀κ : ε₀ * κ₁ ≤ 1 / 8 := by
    have h : ε₀ ≤ 1 / (8 * κ₁) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hε₀ρ : ε₀ * κ₁ ≤ ρ / 4 := by
    have h : ε₀ ≤ ρ / (4 * κ₁) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hε₀Λ : ε₀ * Λ * CΘ ≤ m0 := by
    have h : ε₀ ≤ m0 / (CΘ * Λ + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by nlinarith)] at h
    nlinarith
  refine ⟨C₀, ε₀, M, c, hC₀, hε₀0, hM0, hc0, ?_⟩
  intro W s hW hs x₀ hx₀ hWx hsx
  set ε := ε₀ * Real.exp (-(c * s)) with hε
  have hεpos : 0 < ε := by positivity
  have hexp1 : Real.exp (-(c * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hεε₀ : ε ≤ ε₀ := by
    calc ε = ε₀ * Real.exp (-(c * s)) := rfl
      _ ≤ ε₀ * 1 := mul_le_mul_of_nonneg_left hexp1 hε₀0.le
      _ = ε₀ := mul_one _
  have hε1 : ε ≤ 1 := hεε₀.trans hε₀1
  have hεE1 : ε * Real.exp (c₁ * s) ≤ ε₀ := by
    have h1 : Real.exp (-(c * s)) * Real.exp (c₁ * s) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    calc ε * Real.exp (c₁ * s) = ε₀ * (Real.exp (-(c * s)) * Real.exp (c₁ * s)) := by rw [hε]; ring
      _ ≤ ε₀ * 1 := mul_le_mul_of_nonneg_left h1 hε₀0.le
      _ = ε₀ := mul_one _
  have hεE2 : ε * Real.exp (c * s) = ε₀ := by
    rw [hε, mul_assoc, ← Real.exp_add]
    simp
  -- the centre
  have hx₀ball : complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) X.radius := hx₀.1.2
  have hx₀ball' : complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * X.radius) :=
    Metric.ball_subset_ball (by linarith [X.radius_pos]) hx₀.1.2
  have hx₀room : Pr.pointAt j.val x₀ ∈ mixedSepRoom G X.baseData c₀ Q ρ := hx₀.2.1
  obtain ⟨-, hx₀box, hΘL0, hΘH0, hδ0, hQ0⟩ := hx₀room
  have hQ0' : ‖(Pr.pointAt j.val x₀).1 ⟨Q, hQlt⟩‖ < ρ := hQ0
  have hK0c : ∀ i : Fin 2, ‖(X.baseData.clock i).value (complexOrdinaryPart x₀)‖ ≤ |K₀| := fun i =>
    (hK₀ _ hx₀ball' i).trans (le_abs_self _)
  -- the facts on the ball
  have hfacts : ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
      complexOrdinaryPart x ∈ X.baseData.ordinaryDomain ∧
      complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * X.radius) ∧
      (X.baseData.point x).2 ∈ mixedCoefficientBox S (2 * B.amplitude) (2 * B.inputRadius)
        (2 * B.parameterRadius) ∧
      ‖mixedSepThetaL X.baseData Q (Pr.pointAt j.val x)‖ ≤ 3 / 8 ∧
      ‖mixedSepThetaH X.baseData c₀ Q (Pr.pointAt j.val x)‖ ≤ 3 / 8 ∧
      ‖(Pr.pointAt j.val x).1 ⟨Q, hQlt⟩‖ ≤ 3 / 2 * ρ ∧
      ‖mixedSepDelta X.baseData c₀ Q (Pr.pointAt j.val x)‖ ≤ 3 / 2 * ρ ∧
      (∀ l : Fin m, j.val ≤ l.val → |(flagScales X.baseExtension x l).re| ≤ s + 1) ∧
      x ∈ Pw.extractDomain j.val := by
    intro x hx
    have hd : ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) := by
      rw [Metric.mem_ball, dist_eq_norm] at hx
      exact hx
    obtain ⟨hxo, hxb, hbpt, hclk, hsc, hfac⟩ := hmot j W ε hW hεpos hε1 x₀ x hx₀ball hWx hd
    have hsc' : ∀ l : Fin m, j.val ≤ l.val →
        ‖flagScales X.baseExtension x l - flagScales X.baseExtension x₀ l‖ ≤ ε :=
      fun l hl' => hsc l (Fin.le_iff_val_le_val.mpr hl')
    have hsx' : ∀ l : Fin m, j.val ≤ l.val → |(flagScales X.baseExtension x₀ l).re| ≤ s :=
      fun l hl' => hsx l (Fin.le_iff_val_le_val.mpr hl')
    have hbox : (X.baseData.point x).2 ∈ mixedCoefficientBox S (2 * B.amplitude) (2 * B.inputRadius)
        (2 * B.parameterRadius) := by
      have h := sep_mixedCoefficientBox_of_near hx₀box (hbpt.trans (hεε₀.trans hε₀μ))
      exact ⟨h.1.trans_le (by linarith [B.amplitude_positive, hμa, hε₀μ, hεε₀]),
        h.2.1.trans_le (by linarith [B.amplitude_positive, hμa, hε₀μ, hεε₀]),
        h.2.2.1.trans_le (by linarith [B.input_positive, hμi, hε₀μ, hεε₀]),
        h.2.2.2.trans_le (by linarith [B.parameter_positive, hμp, hε₀μ, hεε₀])⟩
    have hfacB : ∀ t, ‖mixedSepFactor X.baseData c₀ ν Q dec t (complexOrdinaryPart x)‖ ≤ K₁' :=
      fun t => ((hK₁ _ hxb t).trans hK₁K)
    have hsmall1 : ε * κ₁ * Real.exp (c₁ * s) ≤ 1 := by
      have h1 : ε * κ₁ * Real.exp (c₁ * s) = κ₁ * (ε * Real.exp (c₁ * s)) := by ring
      rw [h1]
      nlinarith [hεE1, hε₀κ, hκ₁]
    obtain ⟨hslotd, hslotB⟩ := hθ s ε x₀ x hs hεpos.le hsx' hsc' hfacB hfac (hK0c 0) (hclk 0) hsmall1
    have hH0 : 0 ≤ ε * κ₁ * Real.exp (c₁ * s) := by positivity
    have hHle : ε * κ₁ * Real.exp (c₁ * s) ≤ ρ / 4 := by
      have h1 : ε * κ₁ * Real.exp (c₁ * s) = κ₁ * (ε * Real.exp (c₁ * s)) := by ring
      rw [h1]
      nlinarith [hεE1, hε₀ρ, hκ₁]
    have hH1 : ε * κ₁ * Real.exp (c₁ * s) ≤ 1 := hsmall1
    have hBnn : 0 ≤ |K₁'| * Real.exp (c₁ * s) * Real.exp 1 := by positivity
    have hDq : ε * κ₁ * Real.exp (c₁ * s) + ε * (|K₁'| * Real.exp (c₁ * s) * Real.exp 1 + 1) ≤ ε₀ * Λ := by
      have h1 : ε * κ₁ * Real.exp (c₁ * s) = κ₁ * (ε * Real.exp (c₁ * s)) := by ring
      have h2 : ε * (|K₁'| * Real.exp (c₁ * s) * Real.exp 1 + 1) =
          |K₁'| * Real.exp 1 * (ε * Real.exp (c₁ * s)) + ε := by ring
      rw [h1, h2, hΛ, abs_of_nonneg (by linarith : (0:ℝ) ≤ K₁')]
      have h3 : κ₁ * (ε * Real.exp (c₁ * s)) ≤ κ₁ * ε₀ := mul_le_mul_of_nonneg_left hεE1 hκ₁.le
      have h4 : K₁' * Real.exp 1 * (ε * Real.exp (c₁ * s)) ≤ K₁' * Real.exp 1 * ε₀ :=
        mul_le_mul_of_nonneg_left hεE1 (by positivity)
      nlinarith [h3, h4, hεε₀]
    have hsmallΘ : CΘ * (ε * κ₁ * Real.exp (c₁ * s) + ε * (|K₁'| * Real.exp (c₁ * s) * Real.exp 1 + 1)) ≤
        min (1 / 16) (ρ / 4) := by
      calc CΘ * (ε * κ₁ * Real.exp (c₁ * s) + ε * (|K₁'| * Real.exp (c₁ * s) * Real.exp 1 + 1))
          ≤ CΘ * (ε₀ * Λ) := mul_le_mul_of_nonneg_left hDq hCΘ0
        _ = ε₀ * Λ * CΘ := by ring
        _ ≤ m0 := hε₀Λ
    obtain ⟨hΘLd, hΘHd, hδd⟩ := hΘ (Pr.pointAt j.val x₀) (Pr.pointAt j.val x) (ε * κ₁ * Real.exp (c₁ * s)) ε
      (|K₁'| * Real.exp (c₁ * s) * Real.exp 1) hH0 hH1 hεpos.le hBnn
      (by linarith) (by linarith) (by linarith) (by linarith)
      hslotd (fun t => mul_le_mul_of_nonneg_left (hslotB t) hεpos.le) hclk hK0c hsmallΘ
    have hdiffL : ‖mixedSepThetaL X.baseData Q (Pr.pointAt j.val x) - mixedSepThetaL X.baseData Q (Pr.pointAt j.val x₀)‖ ≤ 1 / 16 :=
      hΘLd.trans (hsmallΘ.trans (min_le_left _ _))
    have hdiffH : ‖mixedSepThetaH X.baseData c₀ Q (Pr.pointAt j.val x) - mixedSepThetaH X.baseData c₀ Q (Pr.pointAt j.val x₀)‖ ≤ 1 / 16 :=
      hΘHd.trans (hsmallΘ.trans (min_le_left _ _))
    have hdiffδ : ‖mixedSepDelta X.baseData c₀ Q (Pr.pointAt j.val x) - mixedSepDelta X.baseData c₀ Q (Pr.pointAt j.val x₀)‖ ≤ ρ / 4 :=
      hδd.trans (hsmallΘ.trans (min_le_right _ _))
    have hdiffQ : ‖(Pr.pointAt j.val x).1 ⟨Q, hQlt⟩ - (Pr.pointAt j.val x₀).1 ⟨Q, hQlt⟩‖ ≤ ρ / 4 :=
      (hslotd ⟨Q, hQlt⟩).trans hHle
    have hΘLx : ‖mixedSepThetaL X.baseData Q (Pr.pointAt j.val x)‖ ≤ 3 / 8 := by
      have := norm_sub_norm_le (mixedSepThetaL X.baseData Q (Pr.pointAt j.val x))
        (mixedSepThetaL X.baseData Q (Pr.pointAt j.val x₀))
      linarith
    have hΘLw : ‖mixedSepThetaL X.baseData Q (Pr.pointAt j.val x)‖ < 1 / 2 := by
      have := norm_sub_norm_le (mixedSepThetaL X.baseData Q (Pr.pointAt j.val x))
        (mixedSepThetaL X.baseData Q (Pr.pointAt j.val x₀))
      linarith
    have hΘHx : ‖mixedSepThetaH X.baseData c₀ Q (Pr.pointAt j.val x)‖ ≤ 3 / 8 := by
      have := norm_sub_norm_le (mixedSepThetaH X.baseData c₀ Q (Pr.pointAt j.val x))
        (mixedSepThetaH X.baseData c₀ Q (Pr.pointAt j.val x₀))
      linarith
    have hΘHw : ‖mixedSepThetaH X.baseData c₀ Q (Pr.pointAt j.val x)‖ < 1 / 2 := by
      have := norm_sub_norm_le (mixedSepThetaH X.baseData c₀ Q (Pr.pointAt j.val x))
        (mixedSepThetaH X.baseData c₀ Q (Pr.pointAt j.val x₀))
      linarith
    have hδx : ‖mixedSepDelta X.baseData c₀ Q (Pr.pointAt j.val x)‖ ≤ 3 / 2 * ρ := by
      have := norm_sub_norm_le (mixedSepDelta X.baseData c₀ Q (Pr.pointAt j.val x))
        (mixedSepDelta X.baseData c₀ Q (Pr.pointAt j.val x₀))
      linarith
    have hδw : ‖mixedSepDelta X.baseData c₀ Q (Pr.pointAt j.val x)‖ < 2 * ρ := by
      have := norm_sub_norm_le (mixedSepDelta X.baseData c₀ Q (Pr.pointAt j.val x))
        (mixedSepDelta X.baseData c₀ Q (Pr.pointAt j.val x₀))
      linarith
    have hQx : ‖(Pr.pointAt j.val x).1 ⟨Q, hQlt⟩‖ ≤ 3 / 2 * ρ := by
      have := norm_sub_norm_le ((Pr.pointAt j.val x).1 ⟨Q, hQlt⟩) ((Pr.pointAt j.val x₀).1 ⟨Q, hQlt⟩)
      linarith
    have hQw : ‖(Pr.pointAt j.val x).1 ⟨Q, hQlt⟩‖ < 2 * ρ := by
      have := norm_sub_norm_le ((Pr.pointAt j.val x).1 ⟨Q, hQlt⟩) ((Pr.pointAt j.val x₀).1 ⟨Q, hQlt⟩)
      linarith
    have hre : ∀ l : Fin m, j.val ≤ l.val → |(flagScales X.baseExtension x l).re| ≤ s + 1 := by
      intro l hl'
      have h3 : |(flagScales X.baseExtension x l - flagScales X.baseExtension x₀ l).re| ≤ ε :=
        (Complex.abs_re_le_norm _).trans (hsc' l hl')
      have e : (flagScales X.baseExtension x l).re = (flagScales X.baseExtension x₀ l).re +
          (flagScales X.baseExtension x l - flagScales X.baseExtension x₀ l).re := by
        simp [Complex.sub_re]
      rw [e]
      exact (abs_add_le _ _).trans (by linarith [hsx' l hl'])
    exact ⟨hxo, hxb, hbox, hΘLx, hΘHx, hQx, hδx, hre, ⟨hxo, ⟨hxo, hbox, hΘLw, hΘHw, hδw, hQw⟩⟩⟩
  have hext : Pr.extract j.val j.isLt.le α = Pw.extract j.val hj α := rfl
  constructor
  · intro x hx
    obtain ⟨-, -, -, -, -, -, -, -, hxW⟩ := hfacts x hx
    rw [hext]
    exact Pw.analyticOnNhd_extract j.val hj α x hxW
  · intro x hx
    obtain ⟨hxY, hxb, hbox, hΘLx, hΘHx, hQx, hδx, hre, -⟩ := hfacts x hx
    rw [Pr.extract_eq_sum j.val hj α hfin x, hM, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β hβ => ?_)
    have hearly : ∀ t : Fin (Q + 2 * m + 2), t.val < Q → (Pr.pointAt j.val x).1 t = 0 :=
      fun t ht => sep_pointAt_clockSlot X ν hν j.val hl x t ht
    have hcoef : ‖smallTaylorCoeff Pr.value (Pr.pointAt j.val x) β‖ ≤ |Mb β| :=
      (hMb β (Pr.pointAt j.val x) hxY hxb hbox hearly hΘLx hΘHx hQx hδx).trans (le_abs_self _)
    have hshsum : ∀ t, ‖Pr.shifted j.val t x‖ ≤ Real.exp (nν t * (s + 1)) * K₁' := by
      intro t
      simp only [FlagPresentation.shifted, norm_mul]
      exact mul_le_mul (sep_norm_flagShiftFrom_le (E := X.baseExtension) j.val
        (mixedSepExponent A c₀ ν Q dec t) x (by linarith) hre) ((hK₁ _ hxb t).trans hK₁K)
        (norm_nonneg _) (Real.exp_pos _).le
    have hprod : ‖∏ t, Pr.shifted j.val t x ^ β t‖ ≤ Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := by
      rw [norm_prod]
      have hprodEq : ∏ t, (Real.exp (nν t * (s + 1)) * K₁') ^ β t =
          Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := by
        rw [Finset.prod_congr rfl (fun t _ => mul_pow (Real.exp (nν t * (s + 1))) K₁' (β t)),
          Finset.prod_mul_distrib]
        congr 1
        · rw [Finset.prod_congr rfl (fun t _ => (Real.exp_nat_mul (nν t * (s + 1)) (β t)).symm),
            ← Real.exp_sum]
          congr 1
          show ∑ t, (β t : ℝ) * (nν t * (s + 1)) = (∑ t, (β t : ℝ) * nν t) * (s + 1)
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by ring
        · exact Finset.prod_pow_eq_pow_sum _ _ _
      calc ∏ t, ‖Pr.shifted j.val t x ^ β t‖
          ≤ ∏ t, (Real.exp (nν t * (s + 1)) * K₁') ^ β t := by
            refine Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) (fun t _ => ?_)
            rw [norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hshsum t) _
        _ = Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := hprodEq
    have hexpc : Real.exp (cβ β * (s + 1)) ≤ Real.exp c * Real.exp (c * s) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hcβc β hβ, hcβ0 β])
    rw [norm_mul]
    calc ‖smallTaylorCoeff Pr.value (Pr.pointAt j.val x) β‖ * ‖∏ t, Pr.shifted j.val t x ^ β t‖
        ≤ |Mb β| * (Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t)) :=
          mul_le_mul hcoef hprod (norm_nonneg _) (abs_nonneg _)
      _ ≤ |Mb β| * (Real.exp c * Real.exp (c * s) * K₁' ^ (∑ t, β t)) := by gcongr
      _ = |Mb β| * K₁' ^ (∑ t, β t) * Real.exp c * Real.exp (c * s) := by ring


end Hilbert16.MixedLayers
