import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalePerturb
/-!
# The chart data of a charge chart move little on small balls around a test input
-/

noncomputable section

set_option maxHeartbeats 1000000

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem pointMotion_flagScaleStep_iterate_stable (F : FlagSignature m k)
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

private theorem pointMotion_flagScaleVector_fixed (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) :
    flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
  have hstable : ∀ i : Fin m,
      (flagScaleStep F B X)^[m + 1] 0 i = (flagScaleStep F B X)^[m] 0 i := by
    intro i
    exact pointMotion_flagScaleStep_iterate_stable F B X m i (by omega)
  funext i
  simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable i

private theorem pointMotion_flagScaleVector_dependent (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) {i : Fin m}
    (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i =
      Complex.exp (∑ q, (F.coefficient i q : ℂ) * flagScaleVector F B X q + B i) := by
  have h := congrFun (pointMotion_flagScaleVector_fixed F B X) i
  change flagScaleStep F B X (flagScaleVector F B X) i = _ at h
  simp [flagScaleStep, hi] at h
  exact h.symm

private theorem pointMotion_flagScaleVector_free (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) {i : Fin m}
    (hi : i ∈ Set.range F.freeNode) :
    flagScaleVector F B X i = X (Classical.choose hi) := by
  have h := congrFun (pointMotion_flagScaleVector_fixed F B X) i
  change flagScaleStep F B X (flagScaleVector F B X) i = _ at h
  simp [flagScaleStep, hi] at h
  exact h.symm

private theorem pointMotion_flagScaleVector_perturb (F : FlagSignature m k) (j : Fin m)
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
            rw [pointMotion_flagScaleVector_free F B' X' hfree,
              pointMotion_flagScaleVector_free F B X hfree]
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
            have hdep' := pointMotion_flagScaleVector_dependent F B' X' hfree
            have hdep := pointMotion_flagScaleVector_dependent F B X hfree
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
                _ ≤ Sc * (δ * Q ^ d) :=
                    mul_le_mul_of_nonneg_right hrowSum (by positivity)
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
                _ ≤ Q * (δ * Q ^ d) :=
                    mul_le_mul_of_nonneg_right hQSc (by positivity)
                _ = δ * Q ^ (d + 1) := by rw [pow_succ]; ring
                _ ≤ δ * Q ^ m := by
                    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ hdle) hδ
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

private theorem pointMotion_analytic_lipschitz {N : ℕ} {f : ComplexSpace N → ℂ}
    {U : Set (ComplexSpace N)} {c : ComplexSpace N} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : AnalyticOnNhd ℂ f U) (hU : Metric.closedBall c (2 * ρ) ⊆ U) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ w ∈ Metric.closedBall c (2 * ρ),
      ∀ w' ∈ Metric.closedBall c (2 * ρ), ‖f w - f w'‖ ≤ L * ‖w - w'‖ := by
  let s := Metric.closedBall c (2 * ρ)
  have hs : IsCompact s := isCompact_closedBall _ _
  have hloc : LocallyLipschitzOn s f := by
    intro w hw
    obtain ⟨K, t, ht, hK⟩ := (hf w (hU hw)).contDiffAt.exists_lipschitzOnWith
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

private def pointMotion_mixedLayoutLinear : ComplexSpace a →L[ℂ]
    ((ℂ × ℂ) × MixedCoefficientPoint S) :=
  ∑ j, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin a => ℂ) j).smulRight
    (mixedDirection (C.layout (Pi.single j 1)))

private theorem pointMotion_mixedLayoutLinear_apply (y : ComplexSpace a) :
    pointMotion_mixedLayoutLinear (C := C) y = mixedComplexLayout C y := by
  simp [pointMotion_mixedLayoutLinear, mixedComplexLayout,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]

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
both clock values and the scales from node `j` on move by at most `ε`. Source: `08-mixed.tex:1138–1225`. -/
theorem MixedWeightedChart.point_motion (X : MixedWeightedChart word A) :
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
  let c : ComplexSpace n := fun i => (b i : ℂ)
  let ρ : ℝ := X.radius
  have hρ : 0 < ρ := X.radius_pos
  have hclosed_data : Metric.closedBall c (2 * ρ) ⊆ X.baseData.ordinaryDomain := by
    intro w hw
    have hw4 : w ∈ Metric.ball c (4 * ρ) :=
      Metric.closedBall_subset_ball (by linarith [X.radius_pos]) hw
    exact X.ball_inside (by simpa [c, ρ] using hw4)
  have hclosed_extension : Metric.closedBall c (2 * ρ) ⊆ X.baseExtension.domain := by
    intro w hw
    have hh := hclosed_data hw
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at hh
    exact hh.1.1.1
  have hclosed_clock (i : Fin 2) :
      Metric.closedBall c (2 * ρ) ⊆ (X.baseData.clock i).domain := by
    intro w hw
    have hh := hclosed_data hw
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at hh
    fin_cases i
    · exact hh.1.1.2
    · exact hh.1.2
  have hclosed_bounded (i : Fin a) :
      Metric.closedBall c (2 * ρ) ⊆ (X.baseData.bounded i).domain := by
    intro w hw
    have hh := hclosed_data hw
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at hh
    exact hh.2 i
  choose Lbg hLbg using fun l : Fin m =>
    pointMotion_analytic_lipschitz hρ (X.baseExtension.background_analytic l) hclosed_extension
  choose Lclock hLclock using fun i : Fin 2 =>
    pointMotion_analytic_lipschitz hρ (X.baseData.clock i).analytic (hclosed_clock i)
  choose Lbounded hLbounded using fun i : Fin a =>
    pointMotion_analytic_lipschitz hρ (X.baseData.bounded i).analytic (hclosed_bounded i)
  let T : ComplexSpace a →L[ℂ] ((ℂ × ℂ) × MixedCoefficientPoint S) :=
    pointMotion_mixedLayoutLinear (C := C)
  let boundedValues (w : ComplexSpace n) : ComplexSpace a :=
    fun i => (X.baseData.bounded i).value w
  let Lvec : ℝ := ∑ i, Lbounded i
  have hLvec : 0 ≤ Lvec := by
    dsimp [Lvec]
    exact Finset.sum_nonneg fun i _ => (hLbounded i).1
  have hvector : ∀ w ∈ Metric.closedBall c (2 * ρ),
      ∀ w' ∈ Metric.closedBall c (2 * ρ),
        ‖boundedValues w - boundedValues w'‖ ≤ Lvec * ‖w - w'‖ := by
    intro w hw w' hw'
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hLvec (norm_nonneg _))).2
    intro i
    have hi := (hLbounded i).2 w hw w' hw'
    have hsum : Lbounded i ≤ Lvec := by
      dsimp [Lvec]
      exact Finset.single_le_sum (f := Lbounded)
        (fun q _ => (hLbounded q).1) (Finset.mem_univ i)
    calc
      ‖(boundedValues w - boundedValues w') i‖ =
          ‖(X.baseData.bounded i).value w - (X.baseData.bounded i).value w'‖ := rfl
      _ ≤ Lbounded i * ‖w - w'‖ := hi
      _ ≤ Lvec * ‖w - w'‖ := mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
  let Lcoeff : ℝ := ‖T‖ * Lvec
  have hLcoeff : 0 ≤ Lcoeff := mul_nonneg (norm_nonneg _) hLvec
  have hcoeff_lipschitz : ∀ w ∈ Metric.closedBall c (2 * ρ),
      ∀ w' ∈ Metric.closedBall c (2 * ρ),
        ‖(mixedComplexLayout C (boundedValues w)).2 -
          (mixedComplexLayout C (boundedValues w')).2‖ ≤ Lcoeff * ‖w - w'‖ := by
    intro w hw w' hw'
    have hEq :
        (mixedComplexLayout C (boundedValues w)).2 -
          (mixedComplexLayout C (boundedValues w')).2 =
        (T (boundedValues w - boundedValues w')).2 := by
      rw [← pointMotion_mixedLayoutLinear_apply (C := C) (boundedValues w),
        ← pointMotion_mixedLayoutLinear_apply (C := C) (boundedValues w')]
      exact congrArg Prod.snd (map_sub T (boundedValues w) (boundedValues w')).symm
    calc
      _ = ‖(T (boundedValues w - boundedValues w')).2‖ := by rw [hEq]
      _ ≤ ‖T (boundedValues w - boundedValues w')‖ := norm_snd_le _
      _ ≤ ‖T‖ * ‖boundedValues w - boundedValues w'‖ := T.le_opNorm _
      _ ≤ Lcoeff * ‖w - w'‖ := by
        have hTnorm : 0 ≤ ‖T‖ := norm_nonneg T
        calc
          ‖T‖ * ‖boundedValues w - boundedValues w'‖ ≤
              ‖T‖ * (Lvec * ‖w - w'‖) :=
                mul_le_mul_of_nonneg_left (hvector w hw w' hw') hTnorm
          _ = Lcoeff * ‖w - w'‖ := by simp [Lcoeff, mul_assoc]
  let L : ℝ := (∑ l, Lbg l) + (∑ i, Lclock i) + Lcoeff
  have hLnonneg : 0 ≤ L := by
    have hbgSum : 0 ≤ ∑ l, Lbg l := Finset.sum_nonneg fun l _ => (hLbg l).1
    have hclockSum : 0 ≤ ∑ i, Lclock i := Finset.sum_nonneg fun i _ => (hLclock i).1
    dsimp [L]
    exact add_nonneg (add_nonneg hbgSum hclockSum) hLcoeff
  have hLbg_le (l : Fin m) : Lbg l ≤ L := by
    have hsingle : Lbg l ≤ ∑ q, Lbg q :=
      Finset.single_le_sum (f := Lbg) (fun q _ => (hLbg q).1) (Finset.mem_univ l)
    have hclocksum : 0 ≤ ∑ i, Lclock i := Finset.sum_nonneg fun i _ => (hLclock i).1
    dsimp [L]
    nlinarith [hsingle, hclocksum, hLcoeff]
  have hLclock_le (i : Fin 2) : Lclock i ≤ L := by
    have hsingle : Lclock i ≤ ∑ q, Lclock q :=
      Finset.single_le_sum (f := Lclock) (fun q _ => (hLclock q).1) (Finset.mem_univ i)
    have hbgSum : 0 ≤ ∑ l, Lbg l := Finset.sum_nonneg fun l _ => (hLbg l).1
    dsimp [L]
    nlinarith [hsingle, hbgSum, hLcoeff]
  have hLcoeff_le : Lcoeff ≤ L := by
    have hbgSum : 0 ≤ ∑ l, Lbg l := Finset.sum_nonneg fun l _ => (hLbg l).1
    have hclockSum : 0 ≤ ∑ i, Lclock i := Finset.sum_nonneg fun i _ => (hLclock i).1
    dsimp [L]
    linarith
  let α : ℝ := L + 1
  have hα : 1 ≤ α := by dsimp [α]; linarith [hLnonneg]
  have hαnonneg : 0 ≤ α := le_trans (by norm_num) hα
  let Sc : ℝ := ∑ i, ∑ l, |F.coefficient i l|
  have hSc : 0 ≤ Sc := by dsimp [Sc]; positivity
  let q : ℝ := 4 * (1 + Sc)
  have hq : 1 ≤ q := by dsimp [q]; nlinarith [hSc]
  have hqnonneg : 0 ≤ q := le_trans (by norm_num) hq
  let C₀ : ℝ := α * q + 2 / ρ + 1
  have hC₀ : 1 ≤ C₀ := by
    dsimp [C₀]
    have hrad : 0 ≤ 2 / ρ := by positivity
    nlinarith [hα, hqnonneg, hrad]
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le (by norm_num) hC₀
  have hC₀α : α ≤ C₀ := by
    dsimp [C₀]
    have hrad : 0 ≤ 2 / ρ := by positivity
    nlinarith [hq, hα, hrad]
  have hC₀q : q ≤ C₀ := by
    dsimp [C₀]
    have hrad : 0 ≤ 2 / ρ := by positivity
    nlinarith [hα, hqnonneg, hrad]
  have hC₀ρ : 2 / ρ ≤ C₀ := by
    dsimp [C₀]
    have hprod : 0 ≤ α * q := mul_nonneg hαnonneg hqnonneg
    linarith
  refine ⟨C₀, hC₀, ?_⟩
  intro j W ε hW hε hεle x₀ x hx₀ hscales hclose
  let den : ℝ := (C₀ * W) ^ (m + 1)
  have hbase : 1 ≤ C₀ * W := by nlinarith [hC₀, hW]
  have hbase_pos : 0 < C₀ * W := lt_of_lt_of_le (by norm_num) hbase
  have hbase_C₀ : C₀ ≤ C₀ * W := by nlinarith [hC₀, hW]
  have hden_C₀ : C₀ ≤ den := by
    dsimp [den]
    rw [pow_succ]
    have hpow : 1 ≤ (C₀ * W) ^ m := one_le_pow₀ hbase
    calc
      C₀ ≤ C₀ * W := hbase_C₀
      _ ≤ (C₀ * W) ^ m * (C₀ * W) := by
        calc
          C₀ * W = 1 * (C₀ * W) := by ring
          _ ≤ (C₀ * W) ^ m * (C₀ * W) :=
            mul_le_mul_of_nonneg_right hpow hbase_pos.le
  have hden_pos : 0 < den := by
    dsimp [den]
    exact pow_pos hbase_pos _
  have hdist_small : ‖x - x₀‖ < ε / C₀ := by
    have hrad : ε / den ≤ ε / C₀ :=
      div_le_div_of_nonneg_left hε.le hC₀pos hden_C₀
    exact lt_of_lt_of_le hclose hrad
  have hInvρ : 1 / C₀ ≤ ρ / 2 := by
    have hinv := one_div_le_one_div_of_le (by positivity : 0 < 2 / ρ) hC₀ρ
    have heq : 1 / (2 / ρ) = ρ / 2 := by field_simp [ne_of_gt hρ]
    rw [heq] at hinv
    exact hinv
  have hερ : ε / C₀ ≤ ρ / 2 := by
    calc
      ε / C₀ ≤ 1 / C₀ := div_le_div_of_nonneg_right hεle hC₀pos.le
      _ ≤ ρ / 2 := hInvρ
  let ordx := complexOrdinaryPart x
  let ordx₀ := complexOrdinaryPart x₀
  have hordnorm : ‖ordx - ordx₀‖ ≤ ‖x - x₀‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    simpa [ordx, ordx₀, complexOrdinaryPart] using
      (norm_le_pi_norm (x - x₀) (Fin.castAdd k i))
  have hordsmall : ‖ordx - ordx₀‖ < ε / C₀ := lt_of_le_of_lt hordnorm hdist_small
  have hx₀norm : ‖ordx₀ - c‖ < ρ := by
    calc
      ‖ordx₀ - c‖ = dist ordx₀ c := (dist_eq_norm _ _).symm
      _ < ρ := Metric.mem_ball.mp hx₀
  have hordball : ‖ordx - c‖ < 3 / 2 * ρ := by
    have htriangle : ‖ordx - c‖ ≤ ‖ordx - ordx₀‖ + ‖ordx₀ - c‖ := by
      calc
        ‖ordx - c‖ = ‖(ordx - ordx₀) + (ordx₀ - c)‖ := by congr 1 <;> abel
        _ ≤ ‖ordx - ordx₀‖ + ‖ordx₀ - c‖ := norm_add_le _ _
    calc
      ‖ordx - c‖ ≤ ‖ordx - ordx₀‖ + ‖ordx₀ - c‖ := htriangle
      _ < ε / C₀ + ρ := add_lt_add hordsmall hx₀norm
      _ ≤ ρ / 2 + ρ := add_le_add hερ (le_rfl)
      _ = 3 / 2 * ρ := by ring
  have hord_mem : ordx ∈ Metric.ball c (3 / 2 * ρ) := by
    apply Metric.mem_ball.mpr
    calc
      dist ordx c = ‖ordx - c‖ := dist_eq_norm _ _
      _ < 3 / 2 * ρ := hordball
  have hord_domain : ordx ∈ X.baseData.ordinaryDomain := by
    apply X.ball_inside
    have hr : 3 / 2 * ρ ≤ 4 * ρ := by nlinarith [hρ]
    have hball : ordx ∈ Metric.ball c (4 * ρ) :=
      Metric.ball_subset_ball hr hord_mem
    simpa [c, ρ] using hball
  have hx₀closed : ordx₀ ∈ Metric.closedBall c (2 * ρ) := by
    have hr : ρ ≤ 2 * ρ := by nlinarith [hρ]
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball hr hx₀)
  have hxclosed : ordx ∈ Metric.closedBall c (2 * ρ) := by
    apply Metric.mem_closedBall.mpr
    calc
      dist ordx c = ‖ordx - c‖ := dist_eq_norm _ _
      _ ≤ 2 * ρ := by
        exact hordball.le.trans (by nlinarith [hρ])
  have hordfree : ∀ t, ‖complexFreePart x t - complexFreePart x₀ t‖ ≤ ‖x - x₀‖ := by
    intro t
    simpa [complexFreePart] using (norm_le_pi_norm (x - x₀) (Fin.natAdd n t))
  have hcoeff_value (z : ComplexSpace (n + k)) :
      (X.data.point z).2 =
        (mixedComplexLayout C (boundedValues (complexOrdinaryPart z))).2 := by
    change ((X.baseData.restrict X.radius X.radius_pos).point z).2 = _
    rw [MixedChartData.restrict_point]
    rfl
  have hclock_value (i : Fin 2) (w : ComplexSpace n) :
      (X.data.clock i).value w = (X.baseData.clock i).value w := by
    change ((X.baseData.restrict X.radius X.radius_pos).clock i).value w = _
    rfl
  have hcoeff_move : ‖(X.data.point x).2 - (X.data.point x₀).2‖ ≤ L * ‖x - x₀‖ := by
    rw [hcoeff_value x, hcoeff_value x₀]
    calc
      ‖(mixedComplexLayout C (boundedValues ordx)).2 -
          (mixedComplexLayout C (boundedValues ordx₀)).2‖ ≤ Lcoeff * ‖ordx - ordx₀‖ :=
            hcoeff_lipschitz ordx hxclosed ordx₀ hx₀closed
      _ ≤ L * ‖ordx - ordx₀‖ :=
        mul_le_mul_of_nonneg_right hLcoeff_le (norm_nonneg _)
      _ ≤ L * ‖x - x₀‖ := mul_le_mul_of_nonneg_left hordnorm hLnonneg
  have hclock_move (i : Fin 2) :
      ‖(X.data.clock i).value ordx - (X.data.clock i).value ordx₀‖ ≤ L * ‖x - x₀‖ := by
    rw [hclock_value i ordx, hclock_value i ordx₀]
    calc
      ‖(X.baseData.clock i).value ordx - (X.baseData.clock i).value ordx₀‖ ≤
          Lclock i * ‖ordx - ordx₀‖ := (hLclock i).2 ordx hxclosed ordx₀ hx₀closed
      _ ≤ L * ‖ordx - ordx₀‖ :=
        mul_le_mul_of_nonneg_right (hLclock_le i) (norm_nonneg _)
      _ ≤ L * ‖x - x₀‖ := mul_le_mul_of_nonneg_left hordnorm hLnonneg
  have hLeps : L * (ε / C₀) ≤ ε := by
    calc
      L * (ε / C₀) ≤ C₀ * (ε / C₀) :=
        mul_le_mul_of_nonneg_right (by linarith [hC₀α]) (div_nonneg hε.le hC₀pos.le)
      _ = ε := by field_simp [ne_of_gt hC₀pos]
  have hLdist : L * ‖x - x₀‖ ≤ ε :=
    le_trans (mul_le_mul_of_nonneg_left hdist_small.le hLnonneg) hLeps
  let δ : ℝ := α * ‖x - x₀‖
  have hδ : 0 ≤ δ := mul_nonneg hαnonneg (norm_nonneg _)
  have hqW : q * W ≤ C₀ * W :=
    mul_le_mul_of_nonneg_right hC₀q (le_trans (by norm_num) hW)
  have hQpow : (q * W) ^ m ≤ (C₀ * W) ^ m :=
    pow_le_pow_left₀ (mul_nonneg hqnonneg (le_trans (by norm_num) hW)) hqW m
  have hαQ : α * (q * W) ^ m ≤ den := by
    calc
      α * (q * W) ^ m ≤ C₀ * (C₀ * W) ^ m :=
        mul_le_mul hC₀α hQpow (by positivity) (by positivity)
      _ ≤ (C₀ * W) * (C₀ * W) ^ m :=
        mul_le_mul_of_nonneg_right hbase_C₀
          (pow_nonneg (le_trans (by norm_num) hbase) _)
      _ = den := by
        dsimp [den]
        rw [pow_succ]
        ring
  have hδQ : δ * (q * W) ^ m ≤ ε := by
    have hterm : (ε / den) * (α * (q * W) ^ m) ≤ ε := by
      calc
        (ε / den) * (α * (q * W) ^ m) ≤ (ε / den) * den :=
          mul_le_mul_of_nonneg_left hαQ (div_nonneg hε.le hden_pos.le)
        _ = ε := by field_simp [ne_of_gt hden_pos]
    calc
      δ * (q * W) ^ m = ‖x - x₀‖ * (α * (q * W) ^ m) := by dsimp [δ]; ring
      _ ≤ (ε / den) * (α * (q * W) ^ m) :=
        mul_le_mul_of_nonneg_right hclose.le
          (mul_nonneg hαnonneg
            (pow_nonneg (mul_nonneg hqnonneg (le_trans (by norm_num) hW)) _))
      _ ≤ ε := hterm
  have hsmall : δ * (4 * (1 + Sc) * W) ^ m ≤ 1 := by
    have h := hδQ
    simpa [q, Sc] using h.trans hεle
  have hB : ∀ l, ‖X.baseExtension.background ordx l -
      X.baseExtension.background ordx₀ l‖ ≤ δ := by
    intro l
    calc
      ‖X.baseExtension.background ordx l - X.baseExtension.background ordx₀ l‖ ≤
          Lbg l * ‖ordx - ordx₀‖ := (hLbg l).2 ordx hxclosed ordx₀ hx₀closed
      _ ≤ L * ‖ordx - ordx₀‖ := mul_le_mul_of_nonneg_right (hLbg_le l) (norm_nonneg _)
      _ ≤ L * ‖x - x₀‖ := mul_le_mul_of_nonneg_left hordnorm hLnonneg
      _ ≤ α * ‖x - x₀‖ := mul_le_mul_of_nonneg_right (by dsimp [α]; linarith) (norm_nonneg _)
      _ = δ := rfl
  have hX : ∀ t, j ≤ F.freeNode t →
      ‖complexFreePart x t - complexFreePart x₀ t‖ ≤ δ := by
    intro t ht
    calc
      ‖complexFreePart x t - complexFreePart x₀ t‖ ≤ ‖x - x₀‖ := hordfree t
      _ = 1 * ‖x - x₀‖ := by ring
      _ ≤ α * ‖x - x₀‖ :=
        mul_le_mul_of_nonneg_right (by linarith [hα]) (norm_nonneg _)
      _ = δ := rfl
  have hZ : ∀ l, j ≤ l → ‖flagScaleVector F
      (X.baseExtension.background ordx₀) (complexFreePart x₀) l‖ ≤ W := by
    intro l hji
    simpa [flagScales, MixedWeightedChart.extension, FlagChartExtension.restrict] using
      hscales l hji
  have hpert := pointMotion_flagScaleVector_perturb F j hW hδ hZ hB hX hsmall
  have hscales_move : ∀ l, j ≤ l →
      ‖flagScales X.extension x l - flagScales X.extension x₀ l‖ ≤ ε := by
    intro l hji
    have h := hpert l hji
    have hδle : δ * (4 * (1 + Sc) * W) ^ m ≤ ε := by simpa [q, Sc] using hδQ
    calc
      ‖flagScales X.extension x l - flagScales X.extension x₀ l‖ ≤
          δ * (4 * (1 + Sc) * W) ^ m := by
            simpa [flagScales, MixedWeightedChart.extension, FlagChartExtension.restrict] using h
      _ ≤ ε := hδle
  refine ⟨hord_domain, hord_mem, ?_, ?_, hscales_move⟩
  · exact hcoeff_move.trans hLdist
  · intro i
    exact (hclock_move i).trans hLdist

end Hilbert16.MixedLayers
