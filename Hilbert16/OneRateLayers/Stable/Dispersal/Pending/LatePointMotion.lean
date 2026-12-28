import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalePerturb
import Hilbert16.OneRateLayers.Pending.LatePointMotion
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableFactorAnalytic
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Motion of the stable data on small balls

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S} {E : FlagChartExtension D}

private def stableLateMotionData {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E)
    (E : FlagChartExtension D) (w : ComplexSpace n) :
    StableBoundedPoint S × (ComplexSpace m × (ℂ × ComplexSpace (m + 3))) :=
  (stableBoundedPointAt Y w,
    (E.background w, (Y.clock.value w, fun t => stableFactor Y t w)))

private theorem analyticOnNhd_stableLateMotionData (A : PrimitiveFlagMap (.stable S C) D)
    (Y : StableChartData A E) :
    AnalyticOnNhd ℂ (stableLateMotionData Y E) Y.ordinaryDomain := by
  intro w hw
  change w ∈ (E.domain ∩ Y.clock.domain) ∩ ⋂ j, (Y.bounded j).domain at hw
  have hboundedValues : AnalyticAt ℂ (fun z : ComplexSpace n =>
      fun j : Fin a => (Y.bounded j).value z) w := by
    apply analyticAt_pi_iff.mpr
    intro j
    have hj : w ∈ (Y.bounded j).domain := Set.mem_iInter.mp hw.2 j
    exact (Y.bounded j).analytic w hj
  let layoutCLM : ComplexSpace a →L[ℂ] ℂ × StableBoundedPoint S :=
    LinearMap.toContinuousLinearMap
      { toFun := stableComplexLayout C
        map_add' := by
          intro x y
          simp [stableComplexLayout, Finset.sum_add_distrib, add_smul]
        map_smul' := by
          intro c x
          simp [stableComplexLayout, Finset.smul_sum, smul_smul] }
  have hlayout : AnalyticAt ℂ
      (fun z : ComplexSpace n => stableComplexLayout C
        (fun j => (Y.bounded j).value z)) w :=
    (layoutCLM.analyticAt _).comp hboundedValues
  have hbounded : AnalyticAt ℂ (fun z : ComplexSpace n => stableBoundedPointAt Y z) w := by
    change AnalyticAt ℂ
      (fun z => (stableComplexLayout C (fun j => (Y.bounded j).value z)).2) w
    exact analyticAt_snd.comp hlayout
  have hbackground : AnalyticAt ℂ (fun z : ComplexSpace n => E.background z) w := by
    apply analyticAt_pi_iff.mpr
    intro l
    exact E.background_analytic l w hw.1.1
  have hclock : AnalyticAt ℂ (fun z : ComplexSpace n => Y.clock.value z) w :=
    Y.clock.analytic w hw.1.2
  have hfactor : AnalyticAt ℂ (fun z : ComplexSpace n =>
      fun t : Fin (m + 3) => stableFactor Y t z) w := by
    apply analyticAt_pi_iff.mpr
    intro t
    exact analyticOnNhd_stableFactor Y t w hw
  exact hbounded.prod (hbackground.prod (hclock.prod hfactor))

private theorem exists_local_lipschitz_of_analyticOnNhd
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {f : X → Y} {U : Set X} {c : X} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : AnalyticOnNhd ℂ f U)
    (hball : Metric.closedBall c (3 * ρ) ⊆ U) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Metric.closedBall c (3 * ρ),
      ∀ y ∈ Metric.closedBall c (3 * ρ), ‖f x - f y‖ ≤ L * ‖x - y‖ := by
  have hcd : ContDiffOn ℝ 1 f (Metric.closedBall c (3 * ρ)) := by
    have hcd' : ContDiffOn ℝ ⊤ f U :=
      (hf.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
    exact (hcd'.mono hball).of_le (by norm_num)
  obtain ⟨L, hL⟩ := hcd.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall c (3 * ρ)) (isCompact_closedBall c (3 * ρ))
  refine ⟨(L : ℝ), by positivity, ?_⟩
  intro x hx y hy
  have h := hL.dist_le_mul x hx y hy
  simpa [dist_eq_norm] using h

private theorem stableLate_flagScaleVector_perturb (F : FlagSignature m k) (j : Fin m)
    {B B' : ComplexSpace m} {X X' : ComplexSpace k} {W δ : ℝ}
    (hW : 1 ≤ W) (hδ : 0 ≤ δ)
    (hZ : ∀ l, j ≤ l → ‖flagScaleVector F B X l‖ ≤ W)
    (hB : ∀ l, ‖B' l - B l‖ ≤ δ)
    (hX : ∀ l, j ≤ F.freeNode l → ‖X' l - X l‖ ≤ δ)
    (hsmall : δ * (4 * (1 + ∑ i, ∑ l, |F.coefficient i l|) * W) ^ m ≤ 1) :
    ∀ l, j ≤ l → ‖flagScaleVector F B' X' l - flagScaleVector F B X l‖ ≤
      δ * (4 * (1 + ∑ i, ∑ l, |F.coefficient i l|) * W) ^ m := by
  classical
  let Z : ComplexSpace m := flagScaleVector F B X
  let Z' : ComplexSpace m := flagScaleVector F B' X'
  let Sc : ℝ := ∑ i, ∑ l, |F.coefficient i l|
  let Q : ℝ := 4 * (1 + Sc) * W
  have hSc : 0 ≤ Sc := by
    dsimp [Sc]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    nlinarith [hSc, hW]
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hQSc : 1 + Sc ≤ Q := by
    dsimp [Q]
    nlinarith [hSc, hW]
  have hfixed (B₀ : ComplexSpace m) (X₀ : ComplexSpace k) :
      flagScaleStep F B₀ X₀ (flagScaleVector F B₀ X₀) = flagScaleVector F B₀ X₀ := by
    have hiterate : ∀ r (i : Fin m), m ≤ r + i.val →
        ((flagScaleStep F B₀ X₀)^[r + 1] 0) i = ((flagScaleStep F B₀ X₀)^[r] 0) i := by
      intro r
      induction r with
      | zero =>
          intro i hi
          omega
      | succ r ih =>
          intro i hi
          conv_lhs => rw [Function.iterate_succ_apply' (flagScaleStep F B₀ X₀) (r + 1) 0]
          conv_rhs => rw [Function.iterate_succ_apply' (flagScaleStep F B₀ X₀) r 0]
          change (if h : i ∈ Set.range F.freeNode then X₀ (Classical.choose h)
              else Complex.exp (∑ l, (F.coefficient i l : ℂ) *
                ((flagScaleStep F B₀ X₀)^[r + 1] 0) l + B₀ i)) =
            (if h : i ∈ Set.range F.freeNode then X₀ (Classical.choose h)
              else Complex.exp (∑ l, (F.coefficient i l : ℂ) *
                ((flagScaleStep F B₀ X₀)^[r] 0) l + B₀ i))
          by_cases hfree : i ∈ Set.range F.freeNode
          · rw [dif_pos hfree, dif_pos hfree]
          · rw [dif_neg hfree, dif_neg hfree]
            apply congrArg Complex.exp
            apply congrArg (· + B₀ i)
            apply Finset.sum_congr rfl
            intro l _
            by_cases hzero : F.coefficient i l = 0
            · simp [hzero]
            · have hlt : i < l := by
                by_contra hle
                exact hzero (F.triangular i l (le_of_not_gt hle))
              have hdepth : m ≤ r + l.val := by omega
              rw [ih l hdepth]
    funext i
    have hstep : flagScaleStep F B₀ X₀ (flagScaleVector F B₀ X₀) =
        (flagScaleStep F B₀ X₀)^[m + 1] 0 :=
      (Function.iterate_succ_apply' (flagScaleStep F B₀ X₀) m 0).symm
    rw [congrFun hstep i]
    exact hiterate m i (by omega)
  have hfixedZ : flagScaleStep F B X Z = Z := by simpa [Z] using hfixed B X
  have hfixedZ' : flagScaleStep F B' X' Z' = Z' := by simpa [Z'] using hfixed B' X'
  have hcoord : ∀ μ (i : Fin m), m - i.val = μ → j ≤ i →
      ‖Z' i - Z i‖ ≤ δ * Q ^ μ := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | h μ ih =>
        intro i hμ hji
        by_cases hfree : i ∈ Set.range F.freeNode
        · let t : Fin k := Classical.choose hfree
          have hnode : F.freeNode t = i := by simpa [t] using Classical.choose_spec hfree
          have hfreeZ : Z i = X t := by
            have h := congrFun hfixedZ i
            simpa [flagScaleStep, hfree, t] using h.symm
          have hfreeZ' : Z' i = X' t := by
            have h := congrFun hfixedZ' i
            simpa [flagScaleStep, hfree, t] using h.symm
          have ht : j ≤ F.freeNode t := by rw [hnode]; exact hji
          have hX' := hX t ht
          rw [hfreeZ', hfreeZ]
          have hpow : 1 ≤ Q ^ μ := one_le_pow₀ hQ
          calc
            ‖X' t - X t‖ ≤ δ := hX'
            _ ≤ δ * Q ^ μ := by
              calc
                δ = δ * 1 := by ring
                _ ≤ δ * Q ^ μ := mul_le_mul_of_nonneg_left hpow hδ
        · have hdepZ : Z i = Complex.exp
              (∑ l, (F.coefficient i l : ℂ) * Z l + B i) := by
            have h := congrFun hfixedZ i
            simpa [flagScaleStep, hfree] using h.symm
          have hdepZ' : Z' i = Complex.exp
              (∑ l, (F.coefficient i l : ℂ) * Z' l + B' i) := by
            have h := congrFun hfixedZ' i
            simpa [flagScaleStep, hfree] using h.symm
          let p : ℕ := m - i.val - 1
          have hpμ : p + 1 = μ := by dsimp [p]; omega
          have hterm : ∀ l : Fin m,
              ‖(F.coefficient i l : ℂ) * (Z' l - Z l)‖ ≤
                |F.coefficient i l| * (δ * Q ^ p) := by
            intro l
            by_cases hzero : F.coefficient i l = 0
            · simp [hzero]
            · have hil : i.val < l.val := by
                by_contra hn
                exact hzero (F.triangular i l
                  (Fin.le_iff_val_le_val.mpr (Nat.le_of_not_gt hn)))
              have hmeasure : m - l.val < μ := by omega
              have hfuture := ih (m - l.val) hmeasure l rfl (by omega)
              have hpow : Q ^ (m - l.val) ≤ Q ^ p :=
                pow_le_pow_right₀ hQ (by dsimp [p]; omega)
              calc
                ‖(F.coefficient i l : ℂ) * (Z' l - Z l)‖ =
                    |F.coefficient i l| * ‖Z' l - Z l‖ := by simp
                _ ≤ |F.coefficient i l| * (δ * Q ^ (m - l.val)) :=
                    mul_le_mul_of_nonneg_left hfuture (abs_nonneg _)
                _ ≤ |F.coefficient i l| * (δ * Q ^ p) := by
                    gcongr
                _ = |F.coefficient i l| * (δ * Q ^ p) := rfl
          have hcoef : ∑ l, |F.coefficient i l| ≤ Sc := by
            dsimp [Sc]
            exact Finset.single_le_sum
              (f := fun i' => ∑ l, |F.coefficient i' l|)
              (fun i' _ => Finset.sum_nonneg fun l _ => abs_nonneg (F.coefficient i' l))
              (Finset.mem_univ i)
          have hsum : ‖∑ l, (F.coefficient i l : ℂ) * (Z' l - Z l)‖ ≤
              Sc * (δ * Q ^ p) := by
            calc
              ‖∑ l, (F.coefficient i l : ℂ) * (Z' l - Z l)‖ ≤
                  ∑ l, ‖(F.coefficient i l : ℂ) * (Z' l - Z l)‖ := norm_sum_le _ _
              _ ≤ ∑ l, |F.coefficient i l| * (δ * Q ^ p) :=
                  Finset.sum_le_sum fun l _ => hterm l
              _ = (∑ l, |F.coefficient i l|) * (δ * Q ^ p) := by rw [← Finset.sum_mul]
              _ ≤ Sc * (δ * Q ^ p) :=
                  mul_le_mul_of_nonneg_right hcoef (mul_nonneg hδ (pow_nonneg hQpos.le _))
          let Δ : ℂ := ∑ l, (F.coefficient i l : ℂ) * (Z' l - Z l) + (B' i - B i)
          have harg : (∑ l, (F.coefficient i l : ℂ) * Z' l + B' i) =
              (∑ l, (F.coefficient i l : ℂ) * Z l + B i) + Δ := by
            dsimp [Δ]
            have hs : (∑ l, (F.coefficient i l : ℂ) * Z' l) =
                (∑ l, (F.coefficient i l : ℂ) * Z l) +
                  ∑ l, (F.coefficient i l : ℂ) * (Z' l - Z l) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro l _
              ring
            rw [hs]
            ring
          have hΔ : ‖Δ‖ ≤ (1 + Sc) * δ * Q ^ p := by
            dsimp [Δ]
            calc
              ‖(∑ l, (F.coefficient i l : ℂ) * (Z' l - Z l)) + (B' i - B i)‖ ≤
                  ‖∑ l, (F.coefficient i l : ℂ) * (Z' l - Z l)‖ + ‖B' i - B i‖ :=
                    norm_add_le _ _
              _ ≤ Sc * (δ * Q ^ p) + δ := add_le_add hsum (hB i)
              _ ≤ Sc * (δ * Q ^ p) + δ * Q ^ p := by
                    have hpone : 1 ≤ Q ^ p := one_le_pow₀ hQ
                    exact add_le_add (le_rfl) (calc
                      δ = δ * 1 := by ring
                      _ ≤ δ * Q ^ p := mul_le_mul_of_nonneg_left hpone hδ)
              _ = (1 + Sc) * δ * Q ^ p := by ring
          have hsmallΔ : ‖Δ‖ ≤ 1 := by
            have hpow : (1 + Sc) * Q ^ p ≤ Q ^ μ := by
              calc
                (1 + Sc) * Q ^ p ≤ Q * Q ^ p :=
                  mul_le_mul_of_nonneg_right hQSc (pow_nonneg hQpos.le _)
                _ = Q ^ (p + 1) := by rw [pow_succ]; ring
                _ = Q ^ μ := by rw [hpμ]
            have hprod := mul_le_mul_of_nonneg_left hpow hδ
            have hsmall' : δ * Q ^ m ≤ 1 := by simpa [Q, Sc] using hsmall
            calc
              ‖Δ‖ ≤ (1 + Sc) * δ * Q ^ p := hΔ
              _ = δ * ((1 + Sc) * Q ^ p) := by ring
              _ ≤ δ * Q ^ μ := hprod
              _ ≤ 1 := by
                have hμm : μ ≤ m := by omega
                have hpower := pow_le_pow_right₀ hQ hμm
                exact (mul_le_mul_of_nonneg_left hpower hδ).trans hsmall'
          have hdiff : Z' i - Z i = Z i * (Complex.exp Δ - 1) := by
            rw [hdepZ', hdepZ, harg, Complex.exp_add]
            ring
          have hZi : ‖Z i‖ ≤ W := hZ i hji
          have hexp := Complex.norm_exp_sub_one_le hsmallΔ
          have hcoeff : 2 * W * (1 + Sc) ≤ Q := by
            dsimp [Q]
            nlinarith [hSc, hW]
          calc
            ‖Z' i - Z i‖ = ‖Z i * (Complex.exp Δ - 1)‖ := by rw [hdiff]
            _ = ‖Z i‖ * ‖Complex.exp Δ - 1‖ := norm_mul _ _
            _ ≤ W * (2 * ‖Δ‖) :=
                mul_le_mul hZi (by simpa [mul_comm] using hexp) (by positivity) (by positivity)
            _ ≤ W * (2 * ((1 + Sc) * δ * Q ^ p)) := by gcongr
            _ = (2 * W * (1 + Sc)) * δ * Q ^ p := by ring
            _ ≤ Q * δ * Q ^ p := by
                gcongr
            _ = δ * Q ^ μ := by
              calc
                Q * δ * Q ^ p = δ * (Q ^ p * Q) := by ring
                _ = δ * Q ^ (p + 1) := by rw [pow_succ]
                _ = δ * Q ^ μ := by rw [hpμ]
  intro l hjl
  have h := hcoord (m - l.val) l rfl hjl
  have hpow : Q ^ (m - l.val) ≤ Q ^ m := pow_le_pow_right₀ hQ (by omega)
  have hmul := mul_le_mul_of_nonneg_left hpow hδ
  calc
    ‖Z' l - Z l‖ ≤ δ * Q ^ (m - l.val) := h
    _ ≤ δ * Q ^ m := hmul

/- Proof sketch. As `stablePoint_motion` (Pending/StablePointMotion.lean). Let `ρ := stableChartRadius A`; `ball (complexify b) (4ρ) ⊆ (stableBaseChartData A).ordinaryDomain` (`ball_stableChartRadius`). The backgrounds `(stableBaseExtension D).background · l`, the clock value, the bounded data `((stableBaseChartData A).bounded j).value`, the clock value and hence each `stableFactor (stableBaseChartData A) t` are analytic on that ball, so their derivatives are bounded on the compact `closedBall (complexify b) (3ρ)` and they are `L`-Lipschitz on the convex `ball (complexify b) (3ρ)` (`Convex.norm_image_sub_le_of_norm_fderiv_le`); `stableBoundedPointAt` is a fixed linear combination of the bounded data (`stableComplexLayout`). The ordinary and free parts move by at most `‖x - x₀‖`. Set `Sc := ∑ i, ∑ l, |F.coefficient i l|` and `C₀ := max 1 (max (L + 1) (4 * (1 + Sc) * (L + 1)) + ρ⁻¹ + 1)`. If `‖x - x₀‖ < ε / (C₀ W)^(m+1)` then `‖x - x₀‖ < ρ` (so the ordinary part is in `ball (complexify b) (2ρ)`), the data move by `≤ L ‖x - x₀‖ ≤ ε`, and `flagScaleVector_perturb` with `δ := (L + 1) ‖x - x₀‖` (its smallness hypothesis holds since `δ (4 (1 + Sc) W)^m ≤ ε ≤ 1`) bounds the motion of the scales from node `j` on by `δ (4 (1 + Sc) W)^m ≤ ε`. -/
/-- On complex balls of radius `ε (C₀ W)^{-(m+1)}` about a point whose ordinary part lies in the restricted ball and whose scales from node `j` on are bounded by `W`, the ordinary part stays in the chart data and in the doubled restricted ball, and the bounded arguments, the backgrounds, the clock remainder, the scales from node `j` on and the ordinary factors move by at most `ε`. -/
theorem stableLatePoint_motion {C : StableCertificate K S} (A : PrimitiveFlagMap (.stable S C) D) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (j : Fin m) (W ε : ℝ), 1 ≤ W → 0 < ε → ε ≤ 1 →
      ∀ x₀ x : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (stableChartRadius A) →
        (∀ l, j ≤ l → ‖flagScales (stableBaseExtension D) x₀ l‖ ≤ W) →
        ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) →
        complexOrdinaryPart x ∈ (stableBaseChartData A).ordinaryDomain ∧
        complexOrdinaryPart x ∈ Metric.ball (complexify b) (2 * stableChartRadius A) ∧
        ‖stableBoundedPointAt (stableBaseChartData A) (complexOrdinaryPart x) -
          stableBoundedPointAt (stableBaseChartData A) (complexOrdinaryPart x₀)‖ ≤ ε ∧
        (∀ l, ‖(stableBaseExtension D).background (complexOrdinaryPart x) l -
          (stableBaseExtension D).background (complexOrdinaryPart x₀) l‖ ≤ ε) ∧
        ‖(stableBaseChartData A).clock.value (complexOrdinaryPart x) -
          (stableBaseChartData A).clock.value (complexOrdinaryPart x₀)‖ ≤ ε ∧
        (∀ l, j ≤ l → ‖flagScales (stableBaseExtension D) x l - flagScales (stableBaseExtension D) x₀ l‖ ≤ ε) ∧
        ∀ t, ‖stableFactor (stableBaseChartData A) t (complexOrdinaryPart x) -
          stableFactor (stableBaseChartData A) t (complexOrdinaryPart x₀)‖ ≤ ε := by
  classical
  let ρ : ℝ := stableChartRadius A
  let Y : StableChartData A (stableBaseExtension D) := stableBaseChartData A
  let E₀ : FlagChartExtension D := stableBaseExtension D
  let data : ComplexSpace n →
      StableBoundedPoint S × (ComplexSpace m × (ℂ × ComplexSpace (m + 3))) :=
    stableLateMotionData (A := A) Y E₀
  have hρ : 0 < ρ := by simpa [ρ] using stableChartRadius_pos A
  have hball4 : Metric.ball (complexify b) (4 * ρ) ⊆ Y.ordinaryDomain := by
    simpa [ρ, Y] using ball_stableChartRadius A
  have hclosed : Metric.closedBall (complexify b) (3 * ρ) ⊆ Y.ordinaryDomain := by
    exact (Metric.closedBall_subset_ball (by nlinarith [hρ])).trans hball4
  have hdataAnalytic : AnalyticOnNhd ℂ data Y.ordinaryDomain := by
    simpa [data] using
      (analyticOnNhd_stableLateMotionData (A := A) (E := E₀) Y)
  obtain ⟨L, hL, hLip⟩ := exists_local_lipschitz_of_analyticOnNhd hρ hdataAnalytic hclosed
  let Sc : ℝ := ∑ i, ∑ l, |F.coefficient i l|
  let C₀ : ℝ := 1 + (L + 1) + (ρ⁻¹ + 1) + 4 * (1 + Sc) * (L + 1)
  have hρinvNonneg : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
  have hScTermNonneg : 0 ≤ 4 * (1 + Sc) * (L + 1) := by positivity
  have hSc : 0 ≤ Sc := by
    dsimp [Sc]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hC₀ : 1 ≤ C₀ := by
    change 1 ≤ 1 + (L + 1) + (ρ⁻¹ + 1) + 4 * (1 + Sc) * (L + 1)
    nlinarith [hL, hρinvNonneg, hScTermNonneg]
  have hC₀L : L + 1 ≤ C₀ := by
    change L + 1 ≤ 1 + (L + 1) + (ρ⁻¹ + 1) + 4 * (1 + Sc) * (L + 1)
    nlinarith [hρinvNonneg, hScTermNonneg]
  have hC₀ρ : ρ⁻¹ + 1 ≤ C₀ := by
    change ρ⁻¹ + 1 ≤ 1 + (L + 1) + (ρ⁻¹ + 1) + 4 * (1 + Sc) * (L + 1)
    nlinarith [hL, hScTermNonneg]
  have hC₀Sc : 4 * (1 + Sc) * (L + 1) ≤ C₀ := by
    change 4 * (1 + Sc) * (L + 1) ≤ 1 + (L + 1) + (ρ⁻¹ + 1) + 4 * (1 + Sc) * (L + 1)
    nlinarith [hL, hρinvNonneg]
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  have hC₀radius : 1 / C₀ < ρ := by
    apply (div_lt_iff₀ hC₀pos).2
    calc
      (1 : ℝ) = ρ * ρ⁻¹ := by rw [mul_inv_cancel₀ (ne_of_gt hρ)]
      _ < ρ * (ρ⁻¹ + 1) := by nlinarith [hρ]
      _ ≤ ρ * C₀ := mul_le_mul_of_nonneg_left hC₀ρ hρ.le
  refine ⟨C₀, hC₀, ?_⟩
  intro j W ε hW hε hε1 x₀ x hx₀ hscales hclose
  have hR : 1 ≤ C₀ * W := by nlinarith [hC₀, hW]
  have hRpos : 0 < C₀ * W := lt_of_lt_of_le zero_lt_one hR
  have hpowBase : C₀ ≤ (C₀ * W) ^ (m + 1) := by
    have hpow : 1 ≤ (C₀ * W) ^ m := one_le_pow₀ hR
    have hCW : C₀ ≤ C₀ * W := by nlinarith [hC₀, hW]
    have hC₀nonneg : 0 ≤ C₀ := le_trans (by norm_num) hC₀
    have hWnonneg : 0 ≤ W := le_trans (by norm_num) hW
    calc
      C₀ = C₀ * 1 := by ring
      _ ≤ C₀ * (C₀ * W) ^ m := mul_le_mul_of_nonneg_left hpow hC₀nonneg
      _ ≤ (C₀ * W) * (C₀ * W) ^ m :=
        mul_le_mul_of_nonneg_right hCW (pow_nonneg (mul_nonneg hC₀nonneg hWnonneg) m)
      _ = (C₀ * W) ^ (m + 1) := by rw [pow_succ]; ring
  have hfrac : ε / (C₀ * W) ^ (m + 1) ≤ ε / C₀ := by
    calc
      ε / (C₀ * W) ^ (m + 1) = ε * ((C₀ * W) ^ (m + 1))⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ ε * C₀⁻¹ := mul_le_mul_of_nonneg_left
        (by
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le hC₀pos hpowBase) (le_of_lt hε)
      _ = ε / C₀ := by rw [div_eq_mul_inv]
  have hdSmall : ‖x - x₀‖ < ε / C₀ := lt_of_lt_of_le hclose hfrac
  have hdC₀ : C₀ * ‖x - x₀‖ < ε := by
    have h := (lt_div_iff₀ hC₀pos).mp hdSmall
    nlinarith [h]
  have hfracOne : ε / (C₀ * W) ^ (m + 1) ≤ 1 / C₀ := by
    calc
      ε / (C₀ * W) ^ (m + 1) ≤ ε / C₀ := hfrac
      _ ≤ 1 / C₀ := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hε1 (inv_nonneg.mpr hC₀pos.le)
  have hordiff :
      ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    change ‖(x - x₀) (Fin.castAdd k i)‖ ≤ ‖x - x₀‖
    exact norm_le_pi_norm (x - x₀) (Fin.castAdd k i)
  have hx₀norm : ‖complexOrdinaryPart x₀ - complexify b‖ < ρ := by
    simpa [Metric.mem_ball, dist_eq_norm, ρ] using hx₀
  have hxnorm : ‖complexOrdinaryPart x - complexify b‖ < 2 * ρ := by
    calc
      ‖complexOrdinaryPart x - complexify b‖ =
          ‖(complexOrdinaryPart x - complexOrdinaryPart x₀) +
            (complexOrdinaryPart x₀ - complexify b)‖ := by congr 1 <;> abel
      _ ≤ ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
          ‖complexOrdinaryPart x₀ - complexify b‖ := norm_add_le _ _
      _ ≤ ‖x - x₀‖ + ‖complexOrdinaryPart x₀ - complexify b‖ :=
        add_le_add_left hordiff _
      _ < ε / (C₀ * W) ^ (m + 1) + ρ := add_lt_add hclose hx₀norm
      _ ≤ 1 / C₀ + ρ := add_le_add_left hfracOne _
      _ < 2 * ρ := by nlinarith [hC₀radius]
  have hxOrdinaryBall : complexOrdinaryPart x ∈ Metric.ball (complexify b) (2 * ρ) := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hxnorm
  have hx₀closed : complexOrdinaryPart x₀ ∈ Metric.closedBall (complexify b) (3 * ρ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hx₀norm.le.trans (by nlinarith [hρ])
  have hxclosed : complexOrdinaryPart x ∈ Metric.closedBall (complexify b) (3 * ρ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hxnorm.le.trans (by nlinarith [hρ])
  have hxOrdinaryDomain : complexOrdinaryPart x ∈ Y.ordinaryDomain :=
    hball4 (Metric.ball_subset_ball (by nlinarith [hρ]) hxOrdinaryBall)
  have hdataLip : ‖data (complexOrdinaryPart x) - data (complexOrdinaryPart x₀)‖ ≤
      L * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ :=
    hLip _ hxclosed _ hx₀closed
  have hdataε : ‖data (complexOrdinaryPart x) - data (complexOrdinaryPart x₀)‖ ≤ ε := by
    calc
      ‖data (complexOrdinaryPart x) - data (complexOrdinaryPart x₀)‖ ≤
          L * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ := hdataLip
      _ ≤ L * ‖x - x₀‖ := mul_le_mul_of_nonneg_left hordiff hL
      _ ≤ C₀ * ‖x - x₀‖ := mul_le_mul_of_nonneg_right (by linarith [hC₀L]) (norm_nonneg _)
      _ ≤ ε := le_of_lt hdC₀
  have hbpε : ‖stableBoundedPointAt Y (complexOrdinaryPart x) -
      stableBoundedPointAt Y (complexOrdinaryPart x₀)‖ ≤ ε := by
    calc
      _ ≤ ‖data (complexOrdinaryPart x) - data (complexOrdinaryPart x₀)‖ := by
        simpa [data, stableLateMotionData] using
          (norm_fst_le (data (complexOrdinaryPart x) - data (complexOrdinaryPart x₀)))
      _ ≤ ε := hdataε
  have hbgLip : ‖E₀.background (complexOrdinaryPart x) -
      E₀.background (complexOrdinaryPart x₀)‖ ≤ L *
        ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ := by
    calc
      _ ≤ ‖(data (complexOrdinaryPart x) - data (complexOrdinaryPart x₀)).2‖ := by
        simpa [data, stableLateMotionData] using
          (norm_fst_le (x := (data (complexOrdinaryPart x) -
            data (complexOrdinaryPart x₀)).2))
      _ ≤ ‖data (complexOrdinaryPart x) - data (complexOrdinaryPart x₀)‖ := norm_snd_le _
      _ ≤ L * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ := hdataLip
  have hδnonneg : 0 ≤ (L + 1) * ‖x - x₀‖ := by positivity
  have hB : ∀ l, ‖E₀.background (complexOrdinaryPart x) l -
      E₀.background (complexOrdinaryPart x₀) l‖ ≤ (L + 1) * ‖x - x₀‖ := by
    intro l
    calc
      ‖E₀.background (complexOrdinaryPart x) l -
          E₀.background (complexOrdinaryPart x₀) l‖ ≤
            ‖E₀.background (complexOrdinaryPart x) -
              E₀.background (complexOrdinaryPart x₀)‖ := by
                change ‖(E₀.background (complexOrdinaryPart x) -
                  E₀.background (complexOrdinaryPart x₀)) l‖ ≤ _
                exact norm_le_pi_norm _ l
      _ ≤ L * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ := hbgLip
      _ ≤ L * ‖x - x₀‖ := mul_le_mul_of_nonneg_left hordiff hL
      _ ≤ (L + 1) * ‖x - x₀‖ := by nlinarith [hL, norm_nonneg (x - x₀)]
  have hX : ∀ l, j ≤ F.freeNode l →
      ‖complexFreePart x l - complexFreePart x₀ l‖ ≤ (L + 1) * ‖x - x₀‖ := by
    intro l _
    have hcomponent : ‖complexFreePart x l - complexFreePart x₀ l‖ ≤ ‖x - x₀‖ := by
      simpa [complexFreePart, Pi.sub_apply] using
        (norm_le_pi_norm (x - x₀) (Fin.natAdd n l))
    nlinarith [hcomponent, hL, norm_nonneg (x - x₀)]
  have hSc : 4 * (1 + Sc) ≤ C₀ := by
    have hLone : 1 ≤ L + 1 := by linarith [hL]
    have h1Sc : 0 ≤ 1 + Sc := by linarith [hSc]
    have hcoefnonneg : 0 ≤ 4 * (1 + Sc) := mul_nonneg (by norm_num) h1Sc
    calc
      4 * (1 + Sc) = 4 * (1 + Sc) * 1 := by ring
      _ ≤ 4 * (1 + Sc) * (L + 1) :=
        mul_le_mul_of_nonneg_left hLone hcoefnonneg
      _ ≤ C₀ := hC₀Sc
  have hQle : 4 * (1 + Sc) * W ≤ C₀ * W :=
    mul_le_mul_of_nonneg_right hSc (by linarith [hW])
  have hC₀leR : C₀ ≤ C₀ * W := by
    calc
      C₀ = C₀ * 1 := by ring
      _ ≤ C₀ * W := mul_le_mul_of_nonneg_left hW (le_of_lt hC₀pos)
  have hLplusleR : L + 1 ≤ C₀ * W := hC₀L.trans hC₀leR
  have hscaleε : ((L + 1) * ‖x - x₀‖) * (4 * (1 + Sc) * W) ^ m ≤ ε := by
    have hscaled : ((L + 1) * ‖x - x₀‖) * (4 * (1 + Sc) * W) ^ m ≤
        (L + 1) * (ε / (C₀ * W) ^ (m + 1)) * (C₀ * W) ^ m := by
      have hfirst : (L + 1) * ‖x - x₀‖ ≤
          (L + 1) * (ε / (C₀ * W) ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left hclose.le (by linarith [hL])
      have hpower : (4 * (1 + Sc) * W) ^ m ≤ (C₀ * W) ^ m :=
        pow_le_pow_left₀ (by positivity) hQle m
      exact mul_le_mul hfirst hpower (by positivity) (by positivity)
    have heq : (L + 1) * (ε / (C₀ * W) ^ (m + 1)) * (C₀ * W) ^ m =
        ((L + 1) * ε) / (C₀ * W) := by
      field_simp [ne_of_gt hRpos]
      <;> ring
    calc
      ((L + 1) * ‖x - x₀‖) * (4 * (1 + Sc) * W) ^ m ≤
          (L + 1) * (ε / (C₀ * W) ^ (m + 1)) * (C₀ * W) ^ m := hscaled
      _ = ((L + 1) * ε) / (C₀ * W) := heq
      _ ≤ ε := by
        apply (div_le_iff₀ hRpos).2
        calc
          (L + 1) * ε ≤ (C₀ * W) * ε :=
            mul_le_mul_of_nonneg_right hLplusleR (le_of_lt hε)
          _ = ε * (C₀ * W) := by ring
  have hsmall : ((L + 1) * ‖x - x₀‖) *
      (4 * (1 + ∑ i, ∑ l, |F.coefficient i l|) * W) ^ m ≤ 1 := by
    have hscaleε' : ((L + 1) * ‖x - x₀‖) *
        (4 * (1 + ∑ i, ∑ l, |F.coefficient i l|) * W) ^ m ≤ ε := by
      simpa [Sc] using hscaleε
    exact hscaleε'.trans hε1
  have hscaleMotion := stableLate_flagScaleVector_perturb F j hW hδnonneg
    (fun l hl => by simpa [flagScales, E₀] using hscales l hl)
    hB hX hsmall
  have hscaleε' : ∀ l, j ≤ l →
      ‖flagScaleVector F (E₀.background (complexOrdinaryPart x)) (complexFreePart x) l -
        flagScaleVector F (E₀.background (complexOrdinaryPart x₀))
          (complexFreePart x₀) l‖ ≤ ε := by
    intro l hl
    exact (hscaleMotion l hl).trans (by simpa [Sc] using hscaleε)
  have hclockε : ‖Y.clock.value (complexOrdinaryPart x) -
      Y.clock.value (complexOrdinaryPart x₀)‖ ≤ ε := by
    calc
      _ ≤ ‖((data (complexOrdinaryPart x) - data (complexOrdinaryPart x₀)).2).2.1‖ := by
        simpa [data, stableLateMotionData] using
          (norm_fst_le (x := ((data (complexOrdinaryPart x) -
            data (complexOrdinaryPart x₀)).2).2))
      _ ≤ ‖(data (complexOrdinaryPart x) - data (complexOrdinaryPart x₀)).2.2‖ := norm_fst_le _
      _ ≤ ‖(data (complexOrdinaryPart x) - data (complexOrdinaryPart x₀)).2‖ := norm_snd_le _
      _ ≤ ‖data (complexOrdinaryPart x) - data (complexOrdinaryPart x₀)‖ := norm_snd_le _
      _ ≤ ε := hdataε
  have hfactorε : ∀ t,
      ‖stableFactor Y t (complexOrdinaryPart x) -
        stableFactor Y t (complexOrdinaryPart x₀)‖ ≤ ε := by
    intro t
    have hvec : ‖(fun t : Fin (m + 3) => stableFactor Y t (complexOrdinaryPart x)) -
        (fun t => stableFactor Y t (complexOrdinaryPart x₀))‖ ≤ ε := by
      calc
        _ ≤ ‖(data (complexOrdinaryPart x) - data (complexOrdinaryPart x₀)).2.2.2‖ := by
          simpa [data, stableLateMotionData] using
            (norm_snd_le (x := ((data (complexOrdinaryPart x) -
              data (complexOrdinaryPart x₀)).2).2))
        _ ≤ ‖(data (complexOrdinaryPart x) - data (complexOrdinaryPart x₀)).2.2‖ := norm_snd_le _
        _ ≤ ‖(data (complexOrdinaryPart x) - data (complexOrdinaryPart x₀)).2‖ := norm_snd_le _
        _ ≤ ‖data (complexOrdinaryPart x) - data (complexOrdinaryPart x₀)‖ := norm_snd_le _
        _ ≤ ε := hdataε
    exact (norm_le_pi_norm _ t).trans hvec
  have hxdom : complexOrdinaryPart x ∈ (stableBaseChartData A).ordinaryDomain := by
    simpa [Y, ρ] using hxOrdinaryDomain
  have hxball : complexOrdinaryPart x ∈ Metric.ball (complexify b)
      (2 * stableChartRadius A) := by simpa [ρ] using hxOrdinaryBall
  have hbp : ‖stableBoundedPointAt (stableBaseChartData A) (complexOrdinaryPart x) -
      stableBoundedPointAt (stableBaseChartData A) (complexOrdinaryPart x₀)‖ ≤ ε := by
    simpa [Y] using hbpε
  have hbg : ∀ l, ‖E₀.background (complexOrdinaryPart x) l -
      E₀.background (complexOrdinaryPart x₀) l‖ ≤ ε := by
    intro l
    have hvec : ‖E₀.background (complexOrdinaryPart x) -
        E₀.background (complexOrdinaryPart x₀)‖ ≤ ε := by
      calc
        _ ≤ ‖(data (complexOrdinaryPart x) - data (complexOrdinaryPart x₀)).2.1‖ := by
          simpa [data, stableLateMotionData] using
            (norm_fst_le (x := (data (complexOrdinaryPart x) -
              data (complexOrdinaryPart x₀)).2))
        _ ≤ ‖(data (complexOrdinaryPart x) - data (complexOrdinaryPart x₀)).2‖ := norm_fst_le _
        _ ≤ ‖data (complexOrdinaryPart x) - data (complexOrdinaryPart x₀)‖ := norm_snd_le _
        _ ≤ ε := hdataε
    exact (norm_le_pi_norm _ l).trans hvec
  have hscalemotion : ∀ l, j ≤ l →
      ‖flagScales E₀ x l - flagScales E₀ x₀ l‖ ≤ ε := by
    intro l hl
    simpa [flagScales] using hscaleε' l hl
  have hfactor : ∀ t, ‖stableFactor (stableBaseChartData A) t (complexOrdinaryPart x) -
      stableFactor (stableBaseChartData A) t (complexOrdinaryPart x₀)‖ ≤ ε := by
    simpa [Y] using hfactorε
  exact ⟨hxdom, hxball, hbp, hbg, hclockε, hscalemotion, hfactor⟩

end Hilbert16.OneRateLayers
