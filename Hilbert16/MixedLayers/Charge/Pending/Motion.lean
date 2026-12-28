import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.Pending.FlagScalePerturb
/-!
# The chart data of a charge chart move little on small balls around a test input
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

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

/- Proof sketch. As `layerLatePoint_motion` (OneRateLayers/Pending/LatePointMotion.lean) with `ρ := X.radius` and
`ball (complexify b) (4ρ) ⊆ X.baseData.ordinaryDomain` (`X.ball_inside`; `fun i => (b i : ℂ)` is `complexify b`; the
restricted `X.data`, `X.extension` have the same values and backgrounds). The
backgrounds `X.extension.background · l` (analytic on `X.extension.domain ⊇ X.data.ordinaryDomain`), both clock values
`(X.data.clock i).value`, the bounded data `(X.data.bounded i).value`  are analytic on the `4ρ` ball, so their derivatives are bounded on the compact
`closedBall (complexify b) (3ρ)` and they are `L`-Lipschitz on the convex ball of radius `2ρ` (`Convex.norm_image_sub_le_of_norm_fderiv_le`); the coefficient point `(X.data.point x).2` is the fixed
linear map `mixedComplexLayout C` of the bounded data. The ordinary and free parts move by at most `‖x - x₀‖`. With
`Sc := ∑ i, ∑ l, |F.coefficient i l|` and `C₀ := max 1 (max (L + 1) (4 * (1 + Sc) * (L + 1)) + 2 / ρ + 1)`, from
`‖x - x₀‖ < ε / (C₀ W)^(m+1) ≤ ρ / 2` the ordinary part lies in the ball of radius `3/2 ρ`, the data move by
`≤ L ‖x - x₀‖ ≤ ε`, and `flagScaleVector_perturb` with `δ := (L + 1) ‖x - x₀‖` bounds the motion of the scales from
node `j` on by `δ (4 (1 + Sc) W)^m ≤ ε`. -/
/-- On complex balls of radius `ε (C₀ W)^{-(m+1)}` about a point whose ordinary part lies in the chart ball and whose
scales from node `j` on are bounded by `W`, the ordinary part stays in the base chart data and the inner chart ball and the coefficient point,
both clock values and the scales from node `j` on move by at most `ε`. -/
theorem MixedChargeChart.point_motion (X : MixedChargeChart G c₀ word A) :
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

end Hilbert16.MixedLayers
