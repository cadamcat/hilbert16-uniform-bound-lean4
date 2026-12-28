import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChartDataRoomGerm
import Hilbert16.OneRateLayers.Pending.FlagScalePerturb
import Hilbert16.OneRateLayers.Pending.LayerFactorAnalytic
/-!
# Motion of the layer data on small balls
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : LayerCertificate K S} {E : FlagChartExtension D}

/-- Perturbation of the triangular scale system on the later nodes, kept local so
that the statement below has no unfinished dependency. -/
private theorem flagScaleVector_perturb_late (F : FlagSignature m k) (j : Fin m)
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
private theorem analytic_lipschitz_on_closedBall {β : Type*} [NormedAddCommGroup β]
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

/-- The Lipschitz estimate on the modelled ball transports to the `ε`-budget. -/
private theorem motion_le_of_lipschitz {β : Type} [NormedAddCommGroup β] [NormedSpace ℂ β]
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

/-- The complexified layout is a continuous linear map. -/
private noncomputable def layerLayoutCLM (C : LayerCertificate K S) :
    ComplexSpace a →L[ℂ] ℂ × LayerBoundedPoint S :=
  LinearMap.toContinuousLinearMap
    { toFun := layerComplexLayout C
      map_add' := by
        intro x y
        simp [layerComplexLayout, Finset.sum_add_distrib, add_smul]
      map_smul' := by
        intro c x
        simp [layerComplexLayout, Finset.smul_sum, smul_smul] }

/-- The complexified bounded point is holomorphic on the chart data's domain. -/
private theorem analyticOnNhd_layerBoundedPointAt {A : PrimitiveFlagMap (.layer S C) D}
    (Y : LayerChartData A E) :
    AnalyticOnNhd ℂ (layerBoundedPointAt Y) Y.ordinaryDomain := by
  classical
  intro w hw
  have hbounded : ∀ j : Fin a, w ∈ (Y.bounded j).domain := by
    intro j
    exact Set.mem_iInter.mp (by
      have h := hw
      rw [LayerChartData.ordinaryDomain] at h
      exact h.2) j
  have hboundedValues : AnalyticAt ℂ
      (fun w : ComplexSpace n => fun j : Fin a => (Y.bounded j).value w) w := by
    refine analyticAt_pi_iff.mpr ?_
    intro j
    exact (Y.bounded j).analytic w (hbounded j)
  have hlayout : AnalyticAt ℂ
      (fun w : ComplexSpace n =>
        layerComplexLayout C (fun j => (Y.bounded j).value w)) w :=
    (layerLayoutCLM C).analyticAt _ |>.comp hboundedValues
  exact analyticAt_snd.comp hlayout

/- Proof sketch. As `layerPoint_motion` (Pending/LayerPointMotion.lean). Let `ρ := layerChartRadius A`; `ball (complexify b) (4ρ) ⊆ (layerBaseChartData A).ordinaryDomain` (`ball_layerChartRadius`). The backgrounds `(layerBaseExtension D).background · l`, the clock value, the bounded data `((layerBaseChartData A).bounded j).value`, the clock value and hence each `layerFactor (layerBaseChartData A) t` are analytic on that ball, so their derivatives are bounded on the compact `closedBall (complexify b) (3ρ)` and they are `L`-Lipschitz on the convex `ball (complexify b) (3ρ)` (`Convex.norm_image_sub_le_of_norm_fderiv_le`); `layerBoundedPointAt` is a fixed linear combination of the bounded data (`layerComplexLayout`). The ordinary and free parts move by at most `‖x - x₀‖`. Set `Sc := ∑ i, ∑ l, |F.coefficient i l|` and `C₀ := max 1 (max (L + 1) (4 * (1 + Sc) * (L + 1)) + ρ⁻¹ + 1)`. If `‖x - x₀‖ < ε / (C₀ W)^(m+1)` then `‖x - x₀‖ < ρ` (so the ordinary part is in `ball (complexify b) (2ρ)`), the data move by `≤ L ‖x - x₀‖ ≤ ε`, and `flagScaleVector_perturb` with `δ := (L + 1) ‖x - x₀‖` (its smallness hypothesis holds since `δ (4 (1 + Sc) W)^m ≤ ε ≤ 1`) bounds the motion of the scales from node `j` on by `δ (4 (1 + Sc) W)^m ≤ ε`. -/
/-- On complex balls of radius `ε (C₀ W)^{-(m+1)}` about a point whose ordinary part lies in the restricted ball and whose scales from node `j` on are bounded by `W`, the ordinary part stays in the chart data and in the doubled restricted ball, and the bounded arguments, the backgrounds, the clock remainder, the scales from node `j` on and the ordinary factors move by at most `ε`. -/
theorem layerLatePoint_motion {C : LayerCertificate K S} (A : PrimitiveFlagMap (.layer S C) D) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (j : Fin m) (W ε : ℝ), 1 ≤ W → 0 < ε → ε ≤ 1 →
      ∀ x₀ x : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (layerChartRadius A) →
        (∀ l, j ≤ l → ‖flagScales (layerBaseExtension D) x₀ l‖ ≤ W) →
        ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) →
        complexOrdinaryPart x ∈ (layerBaseChartData A).ordinaryDomain ∧
        complexOrdinaryPart x ∈ Metric.ball (complexify b) (2 * layerChartRadius A) ∧
        ‖layerBoundedPointAt (layerBaseChartData A) (complexOrdinaryPart x) -
          layerBoundedPointAt (layerBaseChartData A) (complexOrdinaryPart x₀)‖ ≤ ε ∧
        (∀ l, ‖(layerBaseExtension D).background (complexOrdinaryPart x) l -
          (layerBaseExtension D).background (complexOrdinaryPart x₀) l‖ ≤ ε) ∧
        ‖(layerBaseChartData A).clock.value (complexOrdinaryPart x) -
          (layerBaseChartData A).clock.value (complexOrdinaryPart x₀)‖ ≤ ε ∧
        (∀ l, j ≤ l → ‖flagScales (layerBaseExtension D) x l - flagScales (layerBaseExtension D) x₀ l‖ ≤ ε) ∧
        ∀ t, ‖layerFactor (layerBaseChartData A) t (complexOrdinaryPart x) -
          layerFactor (layerBaseChartData A) t (complexOrdinaryPart x₀)‖ ≤ ε := by
  classical
  let E : FlagChartExtension D := layerBaseExtension D
  let Y : LayerChartData A E := layerBaseChartData A
  let ρ : ℝ := layerChartRadius A
  have hρ : 0 < ρ := layerChartRadius_pos A
  have hYopen : IsOpen Y.ordinaryDomain := by
    unfold LayerChartData.ordinaryDomain
    exact (E.domain_open.inter Y.clock.domain_open).inter
      (isOpen_iInter_of_finite fun j => (Y.bounded j).domain_open)
  have hball4 : Metric.ball (complexify b) (4 * ρ) ⊆ Y.ordinaryDomain := by
    simpa [Y, E, ρ] using ball_layerChartRadius A
  have hsub : Metric.closedBall (complexify b) (2 * ρ) ⊆ Y.ordinaryDomain :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball4
  have hsubE : Metric.closedBall (complexify b) (2 * ρ) ⊆ E.domain := by
    intro w hw
    have h := hsub hw
    rw [LayerChartData.ordinaryDomain] at h
    exact h.1.1
  have hsubClock : Metric.closedBall (complexify b) (2 * ρ) ⊆ Y.clock.domain := by
    intro w hw
    have h := hsub hw
    rw [LayerChartData.ordinaryDomain] at h
    exact h.1.2
  have hsubBounded : ∀ j : Fin a, Metric.closedBall (complexify b) (2 * ρ) ⊆
      (Y.bounded j).domain := by
    intro j w hw
    have h := hsub hw
    rw [LayerChartData.ordinaryDomain] at h
    exact Set.mem_iInter.mp h.2 j
  choose Lbg hLbg using fun l : Fin m =>
    analytic_lipschitz_on_closedBall (n := n) (b := b) (f := fun w => E.background w l)
      (hf := E.background_analytic l) (hsub := hsubE)
  choose Lclock hLclock using
    analytic_lipschitz_on_closedBall (n := n) (b := b) (f := Y.clock.value)
      (hf := Y.clock.analytic) (hsub := hsubClock)
  choose Lbd hLbd using fun j : Fin a =>
    analytic_lipschitz_on_closedBall (n := n) (b := b) (f := (Y.bounded j).value)
      (hf := (Y.bounded j).analytic) (hsub := hsubBounded j)
  choose Lfac hLfac using fun t : Fin (m + 3) =>
    analytic_lipschitz_on_closedBall (n := n) (b := b) (f := layerFactor Y t)
      (hf := analyticOnNhd_layerFactor Y t) (hsub := hsub)
  choose Lpt hLpt using
    analytic_lipschitz_on_closedBall (n := n) (b := b) (f := layerBoundedPointAt Y)
      (hf := analyticOnNhd_layerBoundedPointAt Y) (hsub := hsub)
  let L : ℝ := (∑ l : Fin m, Lbg l) + Lclock + (∑ j : Fin a, Lbd j) +
    (∑ t : Fin (m + 3), Lfac t) + Lpt
  have hS1 : 0 ≤ ∑ l : Fin m, Lbg l := Finset.sum_nonneg fun l _ => (hLbg l).1
  have hS2 : 0 ≤ ∑ j : Fin a, Lbd j := Finset.sum_nonneg fun j _ => (hLbd j).1
  have hS3 : 0 ≤ ∑ t : Fin (m + 3), Lfac t := Finset.sum_nonneg fun t _ => (hLfac t).1
  have hS4 : 0 ≤ Lclock := hLclock.1
  have hS5 : 0 ≤ Lpt := hLpt.1
  have hLnonneg : 0 ≤ L := by dsimp [L]; linarith
  have hLbg_le : ∀ l : Fin m, Lbg l ≤ L := by
    intro l
    have hsingle : Lbg l ≤ ∑ q : Fin m, Lbg q :=
      Finset.single_le_sum (f := Lbg) (fun q _ => (hLbg q).1) (Finset.mem_univ l)
    dsimp [L]
    linarith
  have hLclock_le : Lclock ≤ L := by dsimp [L]; linarith
  have hLbd_le : ∀ j : Fin a, Lbd j ≤ L := by
    intro j
    have hsingle : Lbd j ≤ ∑ q : Fin a, Lbd q :=
      Finset.single_le_sum (f := Lbd) (fun q _ => (hLbd q).1) (Finset.mem_univ j)
    dsimp [L]
    linarith
  have hLfac_le : ∀ t : Fin (m + 3), Lfac t ≤ L := by
    intro t
    have hsingle : Lfac t ≤ ∑ q : Fin (m + 3), Lfac q :=
      Finset.single_le_sum (f := Lfac) (fun q _ => (hLfac q).1) (Finset.mem_univ t)
    dsimp [L]
    linarith
  have hLpt_le : Lpt ≤ L := by dsimp [L]; linarith
  let Sc : ℝ := ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l|
  have hSc : 0 ≤ Sc := by
    dsimp [Sc]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  let C₀ : ℝ := max 1 (max (L + 1) (4 * (1 + Sc) * (L + 1)) + ρ⁻¹ + 1)
  have hC₀1 : 1 ≤ C₀ := le_max_left _ _
  have hC₀big : max (L + 1) (4 * (1 + Sc) * (L + 1)) + ρ⁻¹ + 1 ≤ C₀ := le_max_right _ _
  have hM0 : 0 ≤ max (L + 1) (4 * (1 + Sc) * (L + 1)) :=
    le_trans (by linarith) (le_max_left _ _)
  have hρinv : 0 ≤ ρ⁻¹ := by positivity
  have hC₀L : L + 1 ≤ C₀ := by
    have h1 := le_max_left (L + 1) (4 * (1 + Sc) * (L + 1))
    linarith
  have hC₀4 : 4 * (1 + Sc) * (L + 1) ≤ C₀ := by
    have h1 := le_max_right (L + 1) (4 * (1 + Sc) * (L + 1))
    linarith
  have hC₀ρ : ρ⁻¹ ≤ C₀ := by linarith
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀1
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
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hbase1)
    linarith
  have hdist : ‖x - x₀‖ < ε / C₀ :=
    lt_of_lt_of_le hclose (div_le_div_of_nonneg_left hε.le hC₀pos hden_ge)
  have hxε : ‖x - x₀‖ ≤ ε / C₀ := le_of_lt hdist
  have hinvC₀ : 1 / C₀ ≤ ρ := by
    have h := (inv_le_comm₀ hC₀pos hρ).2 hC₀ρ
    simpa [one_div] using h
  have hεC₀div : ε / C₀ ≤ 1 / C₀ := div_le_div_of_nonneg_right hε1 hC₀pos.le
  have hεC₀ρ : ε / C₀ ≤ ρ := le_trans hεC₀div hinvC₀
  have hordmoveρ : ‖w - w₀‖ < ρ :=
    lt_of_le_of_lt hordnorm (lt_of_lt_of_le hdist hεC₀ρ)
  have hw₀ball : w₀ ∈ Metric.ball (complexify b) ρ := by simpa [w₀, ρ] using hx₀
  have hw_dist : dist w₀ w < ρ := by
    rw [dist_eq_norm, norm_sub_rev]
    exact hordmoveρ
  have hw_ball2 : w ∈ Metric.ball (complexify b) (2 * ρ) := by
    rw [Metric.mem_ball]
    calc dist w (complexify b) ≤ dist w w₀ + dist w₀ (complexify b) := dist_triangle _ _ _
      _ < ρ + ρ := by
          have h1 : dist w₀ (complexify b) < ρ := Metric.mem_ball.mp hw₀ball
          have h2 : dist w w₀ < ρ := by rw [dist_comm]; exact hw_dist
          linarith
      _ = 2 * ρ := by ring
  have hw_closed : w ∈ Metric.closedBall (complexify b) (2 * ρ) :=
    Metric.ball_subset_closedBall hw_ball2
  have hw₀_closed : w₀ ∈ Metric.closedBall (complexify b) (2 * ρ) := by
    apply Metric.mem_closedBall.mpr
    calc dist w₀ (complexify b) ≤ ρ := le_of_lt (Metric.mem_ball.mp hw₀ball)
      _ ≤ 2 * ρ := by linarith
  have hw_dom : w ∈ Y.ordinaryDomain := hsub hw_closed
  have hLC₀ : L ≤ C₀ := by linarith
  have hbgmove : ∀ l, ‖E.background w l - E.background w₀ l‖ ≤ ε :=
    fun l => motion_le_of_lipschitz (M := L) (ε := ε) (C₀ := C₀) (w := w) (w₀ := w₀) (x := x) (x₀ := x₀) (f := fun v => E.background v l)
      ((hLbg l).2 w hw_closed w₀ hw₀_closed) (hLbg_le l) hLnonneg hordnorm hxε hLC₀ hC₀pos hε.le
  have hclockmove : ‖Y.clock.value w - Y.clock.value w₀‖ ≤ ε :=
    motion_le_of_lipschitz (M := L) (ε := ε) (C₀ := C₀) (w := w) (w₀ := w₀) (x := x) (x₀ := x₀)
      (f := Y.clock.value)
      (hLclock.2 w hw_closed w₀ hw₀_closed) hLclock_le hLnonneg
      hordnorm hxε hLC₀ hC₀pos hε.le
  have hbdmove : ∀ j : Fin a, ‖(Y.bounded j).value w - (Y.bounded j).value w₀‖ ≤ ε :=
    fun j => motion_le_of_lipschitz (M := L) (ε := ε) (C₀ := C₀) (w := w) (w₀ := w₀) (x := x) (x₀ := x₀) (f := fun v => (Y.bounded j).value v)
      ((hLbd j).2 w hw_closed w₀ hw₀_closed) (hLbd_le j) hLnonneg hordnorm hxε hLC₀ hC₀pos hε.le
  have hfacmove : ∀ t, ‖layerFactor Y t w - layerFactor Y t w₀‖ ≤ ε :=
    fun t => motion_le_of_lipschitz (M := L) (ε := ε) (C₀ := C₀) (w := w) (w₀ := w₀) (x := x) (x₀ := x₀) (f := layerFactor Y t)
      ((hLfac t).2 w hw_closed w₀ hw₀_closed) (hLfac_le t) hLnonneg hordnorm hxε hLC₀ hC₀pos hε.le
  have hptmove : ‖layerBoundedPointAt Y w - layerBoundedPointAt Y w₀‖ ≤ ε :=
    motion_le_of_lipschitz (M := L) (ε := ε) (C₀ := C₀) (w := w) (w₀ := w₀) (x := x) (x₀ := x₀)
      (f := layerBoundedPointAt Y)
      (hLpt.2 w hw_closed w₀ hw₀_closed) hLpt_le hLnonneg hordnorm hxε hLC₀ hC₀pos hε.le
  let δ : ℝ := (L + 1) * ‖x - x₀‖
  have hδ : 0 ≤ δ := mul_nonneg (by linarith) (norm_nonneg _)
  have hδ_den : δ ≤ (L + 1) * (ε / (C₀ * W) ^ (m + 1)) :=
    mul_le_mul_of_nonneg_left (le_of_lt hclose) (by linarith)
  have hZpert : ∀ l, j ≤ l →
      ‖flagScaleVector F (E.background w₀) (complexFreePart x₀) l‖ ≤ W := by
    intro l hl
    simpa [flagScales, w₀] using hZ l hl
  have hBpert : ∀ l, ‖E.background w l - E.background w₀ l‖ ≤ δ := by
    intro l
    have hlip := (hLbg l).2 w hw_closed w₀ hw₀_closed
    have hLfL : Lbg l ≤ L + 1 := by linarith [hLbg_le l]
    calc
      ‖E.background w l - E.background w₀ l‖ ≤ Lbg l * ‖w - w₀‖ := hlip
      _ ≤ (L + 1) * ‖x - x₀‖ := by
          apply mul_le_mul hLfL hordnorm (norm_nonneg _)
          linarith
      _ = δ := by rfl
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
        _ = δ := by rfl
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
    have hfrac : (L + 1) / (C₀ * W) ≤ 1 := (div_le_one (by positivity)).2 hL1
    calc δ * (4 * (1 + Sc) * W) ^ m ≤ ε * ((L + 1) / (C₀ * W)) := hstep1
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hfrac hε.le
      _ = ε := by ring
  have hsmallpert : δ * (4 * (1 + Sc) * W) ^ m ≤ 1 := le_trans hδQ_le hε1
  have hpert := flagScaleVector_perturb_late F j hW hδ hZpert hBpert hXpert hsmallpert
  have hscalemove : ∀ l, j ≤ l → ‖flagScales E x l - flagScales E x₀ l‖ ≤ ε := by
    intro l hl
    have h := hpert l hl
    have hconv : flagScales E x l - flagScales E x₀ l =
        flagScaleVector F (E.background w) (complexFreePart x) l -
          flagScaleVector F (E.background w₀) (complexFreePart x₀) l := by
      simp [flagScales, w, w₀]
    rw [hconv]
    exact le_trans h hδQ_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Y, w] using hw_dom
  · simpa [ρ, w] using hw_ball2
  · simpa [Y, w, w₀] using hptmove
  · intro l; simpa [E, w, w₀] using hbgmove l
  · simpa [Y, w, w₀] using hclockmove
  · intro l hl; simpa [E] using hscalemove l hl
  · intro t; simpa [Y, w, w₀] using hfacmove t

end Hilbert16.OneRateLayers
