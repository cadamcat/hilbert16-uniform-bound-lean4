import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.FlagScalePerturb
import Hilbert16.OneRateLayers.Pending.LayerClockPrimary
/-!
# The passage point moves little on small balls around a test input
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

section Auxiliary

/-- The second component of a finite sum of pairs is the sum of the second
components. -/
private theorem sum_snd_eq {α β : Type} [AddCommMonoid α] [AddCommMonoid β] {ι : Type}
    (s : Finset ι) (G : ι → α × β) : (∑ i ∈ s, G i).2 = ∑ i ∈ s, (G i).2 :=
  map_sum (AddMonoidHom.snd α β) G s

/-- Cauchy estimate for the Fréchet derivative of a holomorphic function along
one direction: on the ball of radius `R` the derivative at a point of the
smaller ball of radius `R - s‖v‖` in the direction `v` is bounded by the
supremum `M` on the ball divided by `s`. -/
private theorem norm_fderiv_apply_le_of_analytic {d : ℕ} {f : ComplexSpace d → ℂ}
    {c : ComplexSpace d} {R M s : ℝ} (_hR : 0 < R)
    (hana : AnalyticOnNhd ℂ f (Metric.ball c R)) (hbnd : ∀ z ∈ Metric.ball c R, ‖f z‖ ≤ M)
    {y v : ComplexSpace d} (hs : 0 < s)
    (hy : y ∈ Metric.ball c (R - s * ‖v‖)) :
    ‖fderiv ℂ f y v‖ ≤ M / s := by
  have hvy : ∀ t : ℂ, ‖t‖ ≤ s → y + t • v ∈ Metric.ball c R := by
    intro t ht
    have h2 : ‖y - c‖ < R - s * ‖v‖ := by
      have h2' := Metric.mem_ball.mp hy
      rwa [dist_eq_norm] at h2'
    have h4 : ‖t‖ * ‖v‖ ≤ s * ‖v‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    have h5 : 0 ≤ s * ‖v‖ := mul_nonneg hs.le (norm_nonneg _)
    have h6 : ‖(y - c) + t • v‖ ≤ ‖y - c‖ + ‖t‖ * ‖v‖ := by
      have h6a : ‖(y - c) + t • v‖ ≤ ‖y - c‖ + ‖t • v‖ := norm_add_le _ _
      rw [norm_smul] at h6a
      exact h6a
    have h7 : y + t • v - c = (y - c) + t • v := by abel
    have hmem : dist (y + t • v) c < R := by
      rw [dist_eq_norm, h7]
      linarith
    exact Metric.mem_ball.mpr hmem
  have hline : ∀ t : ℂ, HasDerivAt (fun u : ℂ => y + u • v) v t := by
    intro t
    have h2 : HasDerivAt (fun u : ℂ => y + u • v) ((1:ℂ) • v) t :=
      ((hasDerivAt_id t).smul_const v).const_add y
    rw [one_smul] at h2
    exact h2
  have hgd : DifferentiableOn ℂ (fun t : ℂ => f (y + t • v))
      ((fun t : ℂ => y + t • v) ⁻¹' Metric.ball c R) := by
    intro t ht
    have hfa : DifferentiableAt ℂ f (y + t • v) := (hana _ ht).differentiableAt
    exact ((hfa.hasFDerivAt.comp_hasDerivAt t (hline t)).differentiableAt).differentiableWithinAt
  have hsub : Metric.closedBall (0:ℂ) s ⊆ (fun t : ℂ => y + t • v) ⁻¹' Metric.ball c R := by
    intro t ht
    exact hvy t (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp ht)
  have hdiffCl : DiffContOnCl ℂ (fun t : ℂ => f (y + t • v)) (Metric.ball (0:ℂ) s) :=
    hgd.diffContOnCl_ball hsub
  have hsphere : ∀ z ∈ Metric.sphere (0:ℂ) s, ‖f (y + z • v)‖ ≤ M := by
    intro z hz
    have hzn : ‖z‖ = s := by
      have hmem := Metric.mem_sphere.mp hz
      simpa [dist_eq_norm] using hmem
    exact hbnd (y + z • v) (hvy z hzn.le)
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs hdiffCl hsphere
  have hyR : y ∈ Metric.ball c R := by
    have h := hvy 0 (by simpa using hs.le)
    simpa using h
  have hderivEq : deriv (fun t : ℂ => f (y + t • v)) 0 = fderiv ℂ f y v := by
    have hfd : HasFDerivAt f (fderiv ℂ f y) y := (hana y hyR).differentiableAt.hasFDerivAt
    exact (hfd.comp_hasDerivAt_of_eq 0 (hline 0) (by simp)).deriv
  rw [hderivEq] at hcauchy
  exact hcauchy

/-- A holomorphic function on the ball of four times a radius is Lipschitz on
the doubled ball: the supremum on the closed tripled ball bounds the derivative
on the ball of two and a half radii by the one-dimensional Cauchy estimate on
the coordinate slices, and the mean value inequality on that convex ball gives
the Lipschitz bound. -/
private theorem exists_lipschitz_on_ball {d : ℕ} (f : ComplexSpace d → ℂ) (c : ComplexSpace d)
    {ρ : ℝ} (hρ : 0 < ρ) (hana : AnalyticOnNhd ℂ f (Metric.ball c (4 * ρ))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y₀ ∈ Metric.ball c (2 * ρ), ∀ y ∈ Metric.ball c (2 * ρ),
      ‖f y - f y₀‖ ≤ L * ‖y - y₀‖ := by
  have h3sub4 : Metric.ball c (3 * ρ) ⊆ Metric.ball c (4 * ρ) :=
    Metric.ball_subset_ball (by linarith)
  have hclsub : Metric.closedBall c (3 * ρ) ⊆ Metric.ball c (4 * ρ) :=
    Metric.closedBall_subset_ball (by linarith)
  have hcont : ContinuousOn f (Metric.closedBall c (3 * ρ)) := hana.continuousOn.mono hclsub
  obtain ⟨M, hM⟩ := (isCompact_closedBall c (3 * ρ)).exists_bound_of_continuousOn hcont
  have hM0 : 0 ≤ M :=
    (norm_nonneg (f c)).trans (hM c (Metric.mem_closedBall_self (by linarith)))
  have hbnd3 : ∀ z ∈ Metric.ball c (3 * ρ), ‖f z‖ ≤ M := fun z hz =>
    hM z (Metric.ball_subset_closedBall hz)
  have hjet : ∀ y ∈ Metric.ball c (5 / 2 * ρ), ∀ l : Fin d,
      ‖fderiv ℂ f y (Pi.single l (1:ℂ))‖ ≤ M / (ρ / 2) := by
    intro y hy l
    have hv1 : ‖(Pi.single l (1:ℂ) : ComplexSpace d)‖ = 1 := by
      simp only [Pi.norm_single, norm_one]
    have hy' : y ∈ Metric.ball c (3 * ρ - (ρ / 2) * 1) :=
      Metric.mem_ball.mpr (by have h := Metric.mem_ball.mp hy; linarith)
    exact norm_fderiv_apply_le_of_analytic (R := 3 * ρ) (M := M) (s := ρ / 2)
      (by linarith) (hana.mono h3sub4) hbnd3 (by linarith)
      (by rw [hv1]; exact hy')
  have hρ2 : 0 ≤ ρ / 2 := by positivity
  have hLip : 0 ≤ (d : ℝ) * (M / (ρ / 2)) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg hM0 hρ2)
  have hder : ∀ y ∈ Metric.ball c (5 / 2 * ρ), ‖fderiv ℂ f y‖ ≤ (d : ℝ) * (M / (ρ / 2)) := by
    intro y hy
    have hoper : ∀ z : ComplexSpace d,
        ‖(fderiv ℂ f y) z‖ ≤ ((d : ℝ) * (M / (ρ / 2))) * ‖z‖ := by
      intro z
      have hA : (fderiv ℂ f y) z = ∑ l, z l • (fderiv ℂ f y) (Pi.single l (1:ℂ)) := by
        have hzdecomp : z = ∑ l, z l • (Pi.single l (1:ℂ) : ComplexSpace d) := pi_eq_sum_univ' z
        have hB : ∀ l : Fin d, (fderiv ℂ f y) (z l • (Pi.single l (1:ℂ) : ComplexSpace d)) =
            z l • (fderiv ℂ f y) (Pi.single l (1:ℂ)) := fun l => map_smul _ _ _
        calc (fderiv ℂ f y) z
            = (fderiv ℂ f y) (∑ l, z l • (Pi.single l (1:ℂ) : ComplexSpace d)) := by
              conv_lhs => rw [hzdecomp]
          _ = ∑ l, (fderiv ℂ f y) (z l • (Pi.single l (1:ℂ) : ComplexSpace d)) :=
              map_sum _ _ _
          _ = ∑ l, z l • (fderiv ℂ f y) (Pi.single l (1:ℂ)) :=
              Finset.sum_congr rfl fun l _ => hB l
      calc ‖(fderiv ℂ f y) z‖ = ‖∑ l, z l • (fderiv ℂ f y) (Pi.single l (1:ℂ))‖ := by rw [hA]
        _ ≤ ∑ l, ‖z l • (fderiv ℂ f y) (Pi.single l (1:ℂ))‖ := norm_sum_le _ _
        _ = ∑ l, ‖z l‖ * ‖(fderiv ℂ f y) (Pi.single l (1:ℂ))‖ :=
            Finset.sum_congr rfl fun l _ => norm_smul _ _
        _ ≤ ∑ l, ‖z‖ * (M / (ρ / 2)) := Finset.sum_le_sum fun l _ =>
            mul_le_mul (norm_le_pi_norm z l) (hjet y hy l) (norm_nonneg _) (norm_nonneg z)
        _ = ((d : ℝ) * ‖z‖) * (M / (ρ / 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            ring
        _ = ((d : ℝ) * (M / (ρ / 2))) * ‖z‖ := by ring
    exact ContinuousLinearMap.opNorm_le_bound (fderiv ℂ f y) hLip hoper
  refine ⟨(d : ℝ) * (M / (ρ / 2)), hLip, ?_⟩
  intro y₀ hy₀ y hy
  have h52 : (2 : ℝ) * ρ ≤ 5 / 2 * ρ := by linarith
  have hy₀' : y₀ ∈ Metric.ball c (5 / 2 * ρ) := Metric.ball_subset_ball h52 hy₀
  have hy' : y ∈ Metric.ball c (5 / 2 * ρ) := Metric.ball_subset_ball h52 hy
  have hdiff : ∀ z ∈ Metric.ball c (5 / 2 * ρ), DifferentiableAt ℂ f z := fun z hz =>
    ((hana.mono h3sub4) z (Metric.ball_subset_ball (by linarith) hz)).differentiableAt
  exact (convex_ball c (5 / 2 * ρ)).norm_image_sub_le_of_norm_fderiv_le hdiff hder hy₀' hy'

end Auxiliary

/- Proof sketch. Let `ρ := layerChartRadius A`, `E₀ := layerBaseExtension D`, `Y₀ := layerBaseChartData A`; `ball (complexify b) (4ρ) ⊆ Y₀.ordinaryDomain` (`ball_layerChartRadius`). Lipschitz constants on `ball (complexify b) (2ρ)` (own lemma): an analytic function on the open `ball (complexify b) (4ρ)` is bounded on the compact `closedBall (complexify b) (3ρ)`, so by Cauchy its derivative is bounded on `ball (complexify b) (2ρ)` (e.g. `complexIndependentJet_bound_of_ball` for single slots), and by the mean value inequality on the convex ball (`Convex.norm_image_sub_le_of_norm_fderiv_le`) it is Lipschitz there: `Lb` for `w ↦ E₀.background w l` (all `l`), `Lc` for `Y₀.clock.value`, `Ld` for `w ↦ layerBoundedPointAt Y₀ w` (finitely many `Y₀.bounded j`, linear `layerComplexLayout`). Let `Sc := ∑ i, ∑ l, |F.coefficient i l|`, `Sk := ∑ l, |clockCoefficients (A.clockExpression 0) l|`. Choose `C₀ ≥ 1` with `C₀ ≥ 1/ρ`, `C₀ ≥ 4 (1 + Sc) * 4 (1 + Lb)`, `C₀ ≥ 8 (Sk + Lc + 1)`, `C₀ ≥ 2 Ld / δ + 1`. For `r := 1 / (C₀ W)^(m+1) ≤ 1/C₀ ≤ ρ`: `‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ < r` (`norm_le_pi_norm`), so the ordinary part lies in `ball (complexify b) (2ρ) ⊆ Y₀.ordinaryDomain`. Backgrounds move by `≤ Lb r`, free coordinates by `≤ r`; `flagScaleVector_perturb F j` with `δ' := (1 + Lb) r` (`hsmall`: `δ' Q^m ≤ (1+Lb)/(C₀ W) · (4(1+Sc)/C₀)^m ≤ 1`) gives scale changes `≤ δ' Q^m ≤ 1/(4 C₀)` at nodes `≥ j`. The clock is `∑ l, c l * flagScales E₀ x l + Y₀.clock.value (ord x)` (`LayerChartData.point`, `flagComplexClock`), and `c l = 0` for `l < j`: by `layer_clock_primary A`, `clockCoefficients (A.clockExpression 0) = (layerPrimary A).coefficient`, which vanishes below `layerLeadNode A` (`(layerPrimary A).positive_leading.choose_spec.2`) and `j ≤ layerLeadNode A`. So the clock moves by `≤ Sk/(4 C₀) + Lc r < 1/2`; the bounded point moves by `≤ Ld r < δ`. -/
set_option maxHeartbeats 4000000

/-- On complex balls of radius `(C₀ W)^{-(m+1)}` about a point whose ordinary part lies in the restricted ball and whose scales from node `j` on are bounded by `W`, the ordinary part stays in the unrestricted chart data, the layer clock moves by less than `1/2` when `j` is at most the leading node, and the bounded arguments move by less than `δ`. -/
theorem layerPoint_motion {C : LayerCertificate K S} (A : PrimitiveFlagMap (.layer S C) D) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ j : Fin m, j ≤ layerLeadNode A → ∀ W : ℝ, 1 ≤ W →
      ∀ x₀ x : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (layerChartRadius A) →
        (∀ l, j ≤ l → ‖flagScales (layerBaseExtension D) x₀ l‖ ≤ W) →
        ‖x - x₀‖ < 1 / (C₀ * W) ^ (m + 1) →
        complexOrdinaryPart x ∈ (layerBaseChartData A).ordinaryDomain ∧
        ‖((layerBaseChartData A).point x).1 - ((layerBaseChartData A).point x₀).1‖ < 1 / 2 ∧
        ‖((layerBaseChartData A).point x).2 - ((layerBaseChartData A).point x₀).2‖ < δ := by
  classical
  have hρ : 0 < layerChartRadius A := layerChartRadius_pos A
  set ρ := layerChartRadius A with hρdef
  set c := complexify b with hcdef
  -- domain membership
  have hball4 : Metric.ball c (4 * ρ) ⊆ (layerBaseChartData A).ordinaryDomain :=
    ball_layerChartRadius A
  have hEdom : ∀ w ∈ Metric.ball c (4 * ρ), w ∈ (layerBaseExtension D).domain :=
    fun w hw => (hball4 hw).1.1
  have hclkokm : ∀ w ∈ Metric.ball c (4 * ρ),
      w ∈ (layerBaseChartData A).clock.domain := fun w hw => (hball4 hw).1.2
  have hbdok : ∀ i : Fin a, ∀ w ∈ Metric.ball c (4 * ρ),
      w ∈ ((layerBaseChartData A).bounded i).domain := fun i w hw =>
    Set.mem_iInter.mp (hball4 hw).2 i
  -- analyticity on the quadrupled ball
  have hbg_ana : ∀ l : Fin m, AnalyticOnNhd ℂ (fun w => (layerBaseExtension D).background w l)
      (Metric.ball c (4 * ρ)) := fun l =>
    ((layerBaseExtension D).background_analytic l).mono (fun w hw => hEdom w hw)
  have hclk_ana : AnalyticOnNhd ℂ ((layerBaseChartData A).clock.value) (Metric.ball c (4 * ρ)) :=
    (layerBaseChartData A).clock.analytic.mono hclkokm
  have hbd_ana : ∀ i : Fin a, AnalyticOnNhd ℂ (((layerBaseChartData A).bounded i).value)
      (Metric.ball c (4 * ρ)) := fun i =>
    ((layerBaseChartData A).bounded i).analytic.mono (hbdok i)
  -- Lipschitz constants on the doubled ball
  have hbgex : ∀ l : Fin m, ∃ L : ℝ, 0 ≤ L ∧ ∀ w₀ ∈ Metric.ball c (2 * ρ),
      ∀ w ∈ Metric.ball c (2 * ρ),
      ‖(layerBaseExtension D).background w l - (layerBaseExtension D).background w₀ l‖ ≤
        L * ‖w - w₀‖ :=
    fun l => exists_lipschitz_on_ball (fun w => (layerBaseExtension D).background w l) c hρ
      (hbg_ana l)
  choose! Lb hLb0 hLb using hbgex
  obtain ⟨Lc, hLc0, hLc⟩ := exists_lipschitz_on_ball ((layerBaseChartData A).clock.value) c hρ
    hclk_ana
  have hbdex : ∀ i : Fin a, ∃ L : ℝ, 0 ≤ L ∧ ∀ w₀ ∈ Metric.ball c (2 * ρ),
      ∀ w ∈ Metric.ball c (2 * ρ),
      ‖((layerBaseChartData A).bounded i).value w - ((layerBaseChartData A).bounded i).value w₀‖ ≤
        L * ‖w - w₀‖ :=
    fun i => exists_lipschitz_on_ball (((layerBaseChartData A).bounded i).value) c hρ (hbd_ana i)
  choose! Lj hLj0 hLj using hbdex
  have hLbU : ∀ l : Fin m, ∀ w₀ ∈ Metric.ball c (2 * ρ), ∀ w ∈ Metric.ball c (2 * ρ),
      ‖(layerBaseExtension D).background w l - (layerBaseExtension D).background w₀ l‖ ≤
        (∑ l', Lb l') * ‖w - w₀‖ := fun l w₀ hw₀ w hw =>
    (hLb l w₀ hw₀ w hw).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ => hLb0 i) (Finset.mem_univ l)) (norm_nonneg _))
  have hLjU : ∀ i : Fin a, ∀ w₀ ∈ Metric.ball c (2 * ρ), ∀ w ∈ Metric.ball c (2 * ρ),
      ‖((layerBaseChartData A).bounded i).value w - ((layerBaseChartData A).bounded i).value w₀‖ ≤
        (∑ i', Lj i') * ‖w - w₀‖ := fun i w₀ hw₀ w hw =>
    (hLj i w₀ hw₀ w hw).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i' _ => hLj0 i') (Finset.mem_univ i)) (norm_nonneg _))
  obtain ⟨Ld, hLdeq⟩ : ∃ Ld : ℝ, Ld = (∑ i', Lj i') *
      ∑ i : Fin a, ‖(layerDirection (C.layout (Pi.single i 1))).2‖ := ⟨_, rfl⟩
  have hLd0 : 0 ≤ Ld := by
    rw [hLdeq]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => hLj0 i)
      (Finset.sum_nonneg fun i _ => norm_nonneg _)
  -- the clock coefficients vanish below the leading node
  obtain ⟨r₀, hr₀⟩ := layer_clock_primary A
  have h1 : A.clockExpression 0 = ClockExpression.primary (layer_clock_primary A).choose :=
    (layer_clock_primary A).choose_spec
  rw [h1] at hr₀
  injection hr₀ with hcr
  have hPrimaryEq : layerPrimary A = A.primary r₀ := by
    show A.primary (layer_clock_primary A).choose = _
    rw [hcr]
  have hcoeffPt : ∀ l : Fin m,
      clockCoefficients (A.clockExpression 0) l = (layerPrimary A).coefficient l := by
    intro l
    rw [h1, hcr, hPrimaryEq]
    rfl
  -- the two components of the passage point in explicit form
  have hpt1 : ∀ x' : ComplexSpace (n + k),
      ((layerBaseChartData A).point x').1 =
        ∑ l, ((layerPrimary A).coefficient l : ℂ) *
            flagScales (layerBaseExtension D) x' l +
          (layerBaseChartData A).clock.value (complexOrdinaryPart x') := by
    intro x'
    have hstep : ((layerBaseChartData A).point x').1 =
        ∑ l, (clockCoefficients (A.clockExpression 0) l : ℂ) *
            flagScales (layerBaseExtension D) x' l +
          (layerBaseChartData A).clock.value (complexOrdinaryPart x') := rfl
    have hsum : (∑ l, (clockCoefficients (A.clockExpression 0) l : ℂ) *
            flagScales (layerBaseExtension D) x' l) =
        ∑ l, ((layerPrimary A).coefficient l : ℂ) *
            flagScales (layerBaseExtension D) x' l :=
      Finset.sum_congr rfl fun l _ => by rw [hcoeffPt l]
    rw [hstep, hsum]
  have hpt2 : ∀ x' : ComplexSpace (n + k),
      ((layerBaseChartData A).point x').2 =
        ∑ i : Fin a, ((layerBaseChartData A).bounded i).value (complexOrdinaryPart x') •
          (layerDirection (C.layout (Pi.single i 1))).2 := by
    intro x'
    change (layerComplexLayout C
      (fun i => ((layerBaseChartData A).bounded i).value (complexOrdinaryPart x'))).2 = _
    exact sum_snd_eq Finset.univ (fun i => ((layerBaseChartData A).bounded i).value (complexOrdinaryPart x') •
      layerDirection (C.layout (Pi.single i 1)))
  -- abbreviations for key scalar constants
  obtain ⟨Sk, hSkeq⟩ : ∃ Sk : ℝ, Sk = ∑ l, ‖((layerPrimary A).coefficient l : ℂ)‖ := ⟨_, rfl⟩
  have hSk0 : 0 ≤ Sk := by rw [hSkeq]; exact Finset.sum_nonneg fun l _ => norm_nonneg _
  set Sc : ℝ := ∑ i, ∑ l, |F.coefficient i l| with hScdef
  have hsumpos : 0 ≤ Sc :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  set Lb_sum : ℝ := ∑ l, Lb l with hLbsumdef
  have hLbsum : 0 ≤ Lb_sum := Finset.sum_nonneg fun l _ => hLb0 l
  set A₁ : ℝ := 4 * (1 + Sc) with hA₁def
  set A₂ : ℝ := 1 + Lb_sum with hA₂def
  set C₀ : ℝ := (1 / ρ) + (4 * A₂ * A₁) + (8 * (Sk + Lc + 1)) + (2 * Ld / δ + 1) + 1 with hC₀def
  have h1rho : 0 ≤ 1 / ρ := div_nonneg (by norm_num) hρ.le
  have htermA : 0 ≤ 4 * A₂ * A₁ := mul_nonneg (by linarith [hLbsum]) (by linarith [hsumpos])
  have hterm8 : 0 ≤ 8 * (Sk + Lc + 1) := by linarith [hSk0, hLc0]
  have htermLd : 0 ≤ 2 * Ld / δ + 1 := by
    have : 0 ≤ 2 * Ld / δ := div_nonneg (mul_nonneg (by norm_num) hLd0) hδ.le
    linarith
  have hC1 : 1 ≤ C₀ := by linarith
  have hCρ : 1 / ρ ≤ C₀ := by linarith
  have hCA1 : 4 * A₂ * A₁ ≤ C₀ := by linarith
  have hC8 : 8 * (Sk + Lc + 1) ≤ C₀ := by linarith
  have hCLd : 2 * Ld / δ + 1 ≤ C₀ := by linarith
  refine ⟨C₀, hC1, ?_⟩
  intro j hjlead W hW x₀ x hx₀ hscale hxlt
  have hC0le : 0 ≤ C₀ := le_trans zero_le_one hC1
  have hCpos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC1
  have hCne : C₀ ≠ 0 := ne_of_gt hCpos
  have hW0 : 0 ≤ W := le_trans zero_le_one hW
  have hWpos : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have hWne : W ≠ 0 := ne_of_gt hWpos
  have hCW : (1:ℝ) ≤ C₀ * W := by nlinarith [hC1, hW]
  have h4CW : (1:ℝ) ≤ 4 * C₀ * W := by nlinarith [hC1, hW]
  have hpow : C₀ ≤ (C₀ * W) ^ (m + 1) := by
    have h1le : 1 ≤ m + 1 := by omega
    have hpow1 : C₀ * W ≤ (C₀ * W) ^ (m + 1) := by
      simpa using pow_le_pow_right₀ hCW h1le
    nlinarith [hC1, hW, hpow1]
  have hr1 : ‖x - x₀‖ < 1 / C₀ := by
    have h5 : 1 / (C₀ * W) ^ (m + 1) ≤ 1 / C₀ :=
      one_div_le_one_div_of_le hCpos hpow
    exact lt_of_lt_of_le hxlt h5
  have hrρ : ‖x - x₀‖ < ρ := by
    have h6 : 1 / C₀ ≤ ρ := by
      rw [div_le_iff₀ hCpos]
      have := (div_le_iff₀ hρ).mp hCρ
      linarith
    exact lt_of_lt_of_le hr1 h6
  have hordle : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    have h7 := norm_le_pi_norm (x - x₀) (Fin.castAdd k i)
    simpa [complexOrdinaryPart] using h7
  have hfreele : ∀ l : Fin k, ‖(complexFreePart x - complexFreePart x₀) l‖ ≤ ‖x - x₀‖ := by
    intro l
    have h8 := norm_le_pi_norm (x - x₀) (Fin.natAdd n l)
    simpa [complexFreePart] using h8
  have hx₀ball2 : complexOrdinaryPart x₀ ∈ Metric.ball c (2 * ρ) :=
    Metric.ball_subset_ball (by linarith) hx₀
  have hordball2 : complexOrdinaryPart x ∈ Metric.ball c (2 * ρ) := by
    have h9 : dist (complexOrdinaryPart x) (complexOrdinaryPart x₀) ≤ ‖x - x₀‖ := by
      rw [dist_eq_norm]; exact hordle
    have h10 : dist (complexOrdinaryPart x₀) c < ρ := Metric.mem_ball.mp hx₀
    have h11 : dist (complexOrdinaryPart x) c ≤
        dist (complexOrdinaryPart x) (complexOrdinaryPart x₀) + dist (complexOrdinaryPart x₀) c :=
      dist_triangle _ _ _
    have h12 : dist (complexOrdinaryPart x) c < 2 * ρ := by linarith
    exact Metric.mem_ball.mpr h12
  refine ⟨hball4 (Metric.ball_subset_ball (by linarith) hordball2), ?_, ?_⟩
  · -- the clock moves by less than one half
    have hδ'0 : 0 ≤ A₂ * ‖x - x₀‖ := mul_nonneg (by linarith [hLbsum]) (norm_nonneg _)
    have hB' : ∀ l : Fin m, ‖(layerBaseExtension D).background (complexOrdinaryPart x) l -
        (layerBaseExtension D).background (complexOrdinaryPart x₀) l‖ ≤
        A₂ * ‖x - x₀‖ := by
      intro l
      have hb := hLbU l (complexOrdinaryPart x₀) hx₀ball2 (complexOrdinaryPart x) hordball2
      have h15 : Lb_sum * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤
          Lb_sum * ‖x - x₀‖ := mul_le_mul_of_nonneg_left hordle hLbsum
      have h16 : Lb_sum * ‖x - x₀‖ ≤ A₂ * ‖x - x₀‖ := by
        have : Lb_sum ≤ A₂ := by linarith
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      linarith [hb, h15, h16]
    have hX' : ∀ l : Fin k, j ≤ F.freeNode l →
        ‖complexFreePart x l - complexFreePart x₀ l‖ ≤ A₂ * ‖x - x₀‖ := by
      intro l _
      have h16 : ‖complexFreePart x l - complexFreePart x₀ l‖ =
          ‖(complexFreePart x - complexFreePart x₀) l‖ := rfl
      rw [h16]
      have : 1 ≤ A₂ := by linarith [hLbsum]
      have hle := mul_le_mul_of_nonneg_right this (norm_nonneg (x - x₀))
      rw [one_mul] at hle
      exact (hfreele l).trans hle
    have hA1pos : (0:ℝ) < A₁ := mul_pos four_pos (by linarith [hsumpos])
    have htl : A₁ / C₀ ≤ 1 := by
      rw [div_le_iff₀ hCpos]
      have h17 : A₁ ≤ 4 * A₂ * A₁ := by
        have : 1 ≤ 4 * A₂ := by linarith [hLbsum]
        have := mul_le_mul_of_nonneg_right this hA1pos.le
        linarith
      linarith [h17, hCA1]
    have htm : (A₁ / C₀) ^ m ≤ A₁ / C₀ := by
      obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
      have hq : (A₁ / C₀) ^ q ≤ 1 :=
        pow_le_one₀ (div_nonneg hA1pos.le hC0le) htl
      rw [pow_succ]
      calc (A₁ / C₀) ^ q * (A₁ / C₀)
          ≤ 1 * (A₁ / C₀) := mul_le_mul_of_nonneg_right hq (div_nonneg hA1pos.le hC0le)
        _ = A₁ / C₀ := one_mul _
    have h4tm : 4 * A₂ * (A₁ / C₀) ^ m ≤ 1 := by
      have h18 : 4 * A₂ * (A₁ / C₀) ≤ 1 := by
        rw [mul_div_assoc', div_le_iff₀ hCpos]
        linarith [hCA1]
      exact (mul_le_mul_of_nonneg_left htm (by linarith [hLbsum])).trans h18
    have hkey : 4 * A₂ * A₁ ^ m ≤ C₀ ^ m := by
      have hiden : A₁ ^ m = (A₁ / C₀) ^ m * C₀ ^ m := by
        calc A₁ ^ m = ((A₁ / C₀) * C₀) ^ m := by rw [div_mul_cancel₀ A₁ hCne]
          _ = (A₁ / C₀) ^ m * C₀ ^ m := mul_pow _ _ m
      rw [hiden]
      calc 4 * A₂ * ((A₁ / C₀) ^ m * C₀ ^ m)
          = (4 * A₂ * (A₁ / C₀) ^ m) * C₀ ^ m := by ring
        _ ≤ 1 * C₀ ^ m := mul_le_mul_of_nonneg_right h4tm (pow_nonneg hC0le m)
        _ = C₀ ^ m := one_mul _
    have hA : A₂ * (A₁ * W) ^ m * (4 * C₀ * W) ≤ (C₀ * W) ^ (m + 1) := by
      have hWpow : 0 ≤ W ^ m := pow_nonneg hW0 m
      have hWsucc : W ^ m * W = W ^ (m + 1) := by rw [pow_succ]
      have hCsucc : C₀ ^ m * C₀ = C₀ ^ (m + 1) := by rw [pow_succ]
      calc A₂ * (A₁ * W) ^ m * (4 * C₀ * W)
          = (4 * A₂ * A₁ ^ m) * (W ^ m * W) * C₀ := by
            rw [mul_pow]; ring
        _ ≤ (C₀ ^ m) * (W ^ m * W) * C₀ := by
            refine mul_le_mul_of_nonneg_right ?_ hC0le
            exact mul_le_mul_of_nonneg_right hkey (mul_nonneg hWpow hW0)
        _ = (C₀ ^ m * C₀) * (W ^ m * W) := by ring
        _ = C₀ ^ (m + 1) * W ^ (m + 1) := by rw [hCsucc, hWsucc]
        _ = (C₀ * W) ^ (m + 1) := (mul_pow C₀ W (m + 1)).symm
    have hrmul : ‖x - x₀‖ * (C₀ * W) ^ (m + 1) < 1 := by
      have hpos : 0 < (C₀ * W) ^ (m + 1) := pow_pos (mul_pos hCpos hWpos) (m + 1)
      rwa [← lt_div_iff₀ hpos]
    have hεraw : A₂ * ‖x - x₀‖ * (A₁ * W) ^ m ≤ 1 / (4 * C₀ * W) := by
      refine (le_div_iff₀ (by positivity)).2 ?_
      have h1 : A₂ * ‖x - x₀‖ * (A₁ * W) ^ m * (4 * C₀ * W) ≤ ‖x - x₀‖ * (C₀ * W) ^ (m + 1) := by
        calc A₂ * ‖x - x₀‖ * (A₁ * W) ^ m * (4 * C₀ * W)
            = ‖x - x₀‖ * (A₂ * (A₁ * W) ^ m * (4 * C₀ * W)) := by ring
          _ ≤ ‖x - x₀‖ * (C₀ * W) ^ (m + 1) := mul_le_mul_of_nonneg_left hA (norm_nonneg _)
      linarith [h1, hrmul]
    have hsmall : A₂ * ‖x - x₀‖ * (A₁ * W) ^ m ≤ 1 := by
      have h23 : 1 / (4 * C₀ * W) ≤ 1 / 4 :=
        one_div_le_one_div_of_le four_pos (by linarith [hCW])
      exact hεraw.trans (h23.trans (by norm_num))
    have hpert := flagScaleVector_perturb F j hW hδ'0 hscale hB' hX' hsmall
    have hZmotion : ∀ l, j ≤ l → ‖flagScales (layerBaseExtension D) x l -
        flagScales (layerBaseExtension D) x₀ l‖ ≤ 1 / (4 * C₀ * W) := fun l hl =>
      (hpert l hl).trans hεraw
    have hclkmotion : ‖(layerBaseChartData A).clock.value (complexOrdinaryPart x) -
        (layerBaseChartData A).clock.value (complexOrdinaryPart x₀)‖ ≤ Lc * ‖x - x₀‖ := by
      have hb := hLc (complexOrdinaryPart x₀) hx₀ball2 (complexOrdinaryPart x) hordball2
      exact hb.trans (mul_le_mul_of_nonneg_left hordle hLc0)
    have hclockdiff : ((layerBaseChartData A).point x).1 - ((layerBaseChartData A).point x₀).1 =
        (∑ l, ((layerPrimary A).coefficient l : ℂ) *
          (flagScales (layerBaseExtension D) x l - flagScales (layerBaseExtension D) x₀ l)) +
        ((layerBaseChartData A).clock.value (complexOrdinaryPart x) -
          (layerBaseChartData A).clock.value (complexOrdinaryPart x₀)) := by
      have hsumeq : (∑ l, ((layerPrimary A).coefficient l : ℂ) *
            flagScales (layerBaseExtension D) x l) -
          (∑ l, ((layerPrimary A).coefficient l : ℂ) *
            flagScales (layerBaseExtension D) x₀ l) =
          ∑ l, ((layerPrimary A).coefficient l : ℂ) *
            (flagScales (layerBaseExtension D) x l - flagScales (layerBaseExtension D) x₀ l) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      have hval : ∀ A₁' A₂' B₁' B₂' : ℂ, (A₁' + B₁') - (A₂' + B₂') = (A₁' - A₂') + (B₁' - B₂') := by
        intro A₁' A₂' B₁' B₂'; ring
      rw [hpt1 x, hpt1 x₀, hval, hsumeq]
    have hlead : ∀ l : Fin m, l < j → (layerPrimary A).coefficient l = 0 := fun l hl =>
      (layerPrimary A).positive_leading.choose_spec.2 l (lt_of_lt_of_le hl hjlead)
    have hsumbound : ∑ l, ‖((layerPrimary A).coefficient l : ℂ)‖ *
        ‖flagScales (layerBaseExtension D) x l - flagScales (layerBaseExtension D) x₀ l‖ ≤
        Sk * (1 / (4 * C₀ * W)) := by
      have hterm_le : ∀ l : Fin m, ‖((layerPrimary A).coefficient l : ℂ)‖ *
          ‖flagScales (layerBaseExtension D) x l - flagScales (layerBaseExtension D) x₀ l‖ ≤
          ‖((layerPrimary A).coefficient l : ℂ)‖ * (1 / (4 * C₀ * W)) := by
        intro l
        by_cases hjl : j ≤ l
        · exact mul_le_mul_of_nonneg_left (hZmotion l hjl) (norm_nonneg _)
        · have hlj : l < j := lt_of_not_ge hjl
          have hzero := hlead l hlj
          have hzero' : ((layerPrimary A).coefficient l : ℂ) = 0 := by simp [hzero]
          rw [hzero']
          simp
      calc ∑ l, ‖((layerPrimary A).coefficient l : ℂ)‖ *
            ‖flagScales (layerBaseExtension D) x l - flagScales (layerBaseExtension D) x₀ l‖
          ≤ ∑ l, ‖((layerPrimary A).coefficient l : ℂ)‖ * (1 / (4 * C₀ * W)) :=
            Finset.sum_le_sum fun l _ => hterm_le l
        _ = (∑ l, ‖((layerPrimary A).coefficient l : ℂ)‖) * (1 / (4 * C₀ * W)) :=
            (Finset.sum_mul _ _ _).symm
        _ = Sk * (1 / (4 * C₀ * W)) := by rw [hSkeq]
    have hclockbound : ‖((layerBaseChartData A).point x).1 - ((layerBaseChartData A).point x₀).1‖ ≤
        Sk * (1 / (4 * C₀ * W)) + Lc * (1 / C₀) := by
      have hterm : ∀ l : Fin m, ‖((layerPrimary A).coefficient l : ℂ) *
          (flagScales (layerBaseExtension D) x l - flagScales (layerBaseExtension D) x₀ l)‖ =
          ‖((layerPrimary A).coefficient l : ℂ)‖ *
          ‖flagScales (layerBaseExtension D) x l - flagScales (layerBaseExtension D) x₀ l‖ :=
        fun l => norm_mul _ _
      have hsumterm : ∑ l, ‖((layerPrimary A).coefficient l : ℂ) *
          (flagScales (layerBaseExtension D) x l - flagScales (layerBaseExtension D) x₀ l)‖ =
          ∑ l, ‖((layerPrimary A).coefficient l : ℂ)‖ *
          ‖flagScales (layerBaseExtension D) x l - flagScales (layerBaseExtension D) x₀ l‖ :=
        Finset.sum_congr rfl fun l _ => hterm l
      have hsumnorm : ‖∑ l, ((layerPrimary A).coefficient l : ℂ) *
          (flagScales (layerBaseExtension D) x l - flagScales (layerBaseExtension D) x₀ l)‖ ≤
          ∑ l, ‖((layerPrimary A).coefficient l : ℂ) *
            (flagScales (layerBaseExtension D) x l - flagScales (layerBaseExtension D) x₀ l)‖ :=
        norm_sum_le _ _
      have hclockpart : ‖(layerBaseChartData A).clock.value (complexOrdinaryPart x) -
          (layerBaseChartData A).clock.value (complexOrdinaryPart x₀)‖ ≤ Lc * (1 / C₀) :=
        hclkmotion.trans (mul_le_mul_of_nonneg_left hr1.le hLc0)
      rw [hclockdiff]
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ?_ hclockpart
      exact hsumnorm.trans (hsumterm.le.trans hsumbound)
    have hlast : Sk * (1 / (4 * C₀ * W)) + Lc * (1 / C₀) < 1 / 2 := by
      have h1a : Sk * (1 / (4 * C₀ * W)) ≤ Sk / (4 * C₀) := by
        have h4CW_ge : 4 * C₀ ≤ 4 * C₀ * W := by nlinarith [hW, hCpos]
        have hinv : 1 / (4 * C₀ * W) ≤ 1 / (4 * C₀) :=
          one_div_le_one_div_of_le (mul_pos four_pos hCpos) h4CW_ge
        calc Sk * (1 / (4 * C₀ * W))
            ≤ Sk * (1 / (4 * C₀)) := mul_le_mul_of_nonneg_left hinv hSk0
          _ = Sk / (4 * C₀) := by rw [mul_one_div]
      have h1b : Lc * (1 / C₀) = (4 * Lc) / (4 * C₀) := by
        rw [mul_one_div, mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)]
      have h1c : Sk / (4 * C₀) + (4 * Lc) / (4 * C₀) = (Sk + 4 * Lc) / (4 * C₀) := by ring
      have h1d : (Sk + 4 * Lc) / (4 * C₀) < 1 / 2 := by
        rw [div_lt_iff₀ (mul_pos four_pos hCpos)]
        linarith [hC8]
      linarith [h1a, h1b, h1c, h1d]
    exact hclockbound.trans_lt hlast
  · -- the bounded arguments move by less than δ
    have hdiff2 : ((layerBaseChartData A).point x).2 - ((layerBaseChartData A).point x₀).2 =
        ∑ i : Fin a, (((layerBaseChartData A).bounded i).value (complexOrdinaryPart x) -
          ((layerBaseChartData A).bounded i).value (complexOrdinaryPart x₀)) •
          (layerDirection (C.layout (Pi.single i 1))).2 := by
      rw [hpt2 x, hpt2 x₀, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [sub_smul]
    have hbnd2 : ‖((layerBaseChartData A).point x).2 - ((layerBaseChartData A).point x₀).2‖ ≤
        Ld * ‖x - x₀‖ := by
      rw [hdiff2, hLdeq]
      calc ‖∑ i : Fin a, (((layerBaseChartData A).bounded i).value (complexOrdinaryPart x) -
            ((layerBaseChartData A).bounded i).value (complexOrdinaryPart x₀)) •
            (layerDirection (C.layout (Pi.single i 1))).2‖
          ≤ ∑ i : Fin a, ‖(((layerBaseChartData A).bounded i).value (complexOrdinaryPart x) -
              ((layerBaseChartData A).bounded i).value (complexOrdinaryPart x₀)) •
              (layerDirection (C.layout (Pi.single i 1))).2‖ := norm_sum_le _ _
        _ = ∑ i : Fin a, ‖(((layerBaseChartData A).bounded i).value (complexOrdinaryPart x) -
              ((layerBaseChartData A).bounded i).value (complexOrdinaryPart x₀))‖ *
              ‖(layerDirection (C.layout (Pi.single i 1))).2‖ :=
              Finset.sum_congr rfl fun i _ => norm_smul _ _
        _ ≤ ∑ i : Fin a, ((∑ i', Lj i') * ‖x - x₀‖) *
              ‖(layerDirection (C.layout (Pi.single i 1))).2‖ := Finset.sum_le_sum fun i _ => by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              have hb := hLjU i (complexOrdinaryPart x₀) hx₀ball2 (complexOrdinaryPart x) hordball2
              exact hb.trans (mul_le_mul_of_nonneg_left hordle
                (Finset.sum_nonneg fun i _ => hLj0 i))
        _ = ((∑ i', Lj i') * ∑ i : Fin a, ‖(layerDirection (C.layout (Pi.single i 1))).2‖) *
              ‖x - x₀‖ := by
              rw [← Finset.mul_sum]; ring
    have hCLdδ : 2 * Ld ≤ δ * C₀ := by
      have h27 : δ * (2 * Ld / δ + 1) ≤ δ * C₀ := mul_le_mul_of_nonneg_left hCLd hδ.le
      have h28 : 2 * Ld ≤ δ * (2 * Ld / δ + 1) := by
        rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hδ)]
        linarith
      exact h28.trans h27
    refine lt_of_le_of_lt hbnd2 ?_
    by_cases hLdz : Ld = 0
    · rw [hLdz, zero_mul]; exact hδ
    · have hLdpos : 0 < Ld := lt_of_le_of_ne hLd0 (Ne.symm hLdz)
      have hstep : Ld * ‖x - x₀‖ < Ld * (1 / C₀) := mul_lt_mul_of_pos_left hr1 hLdpos
      have hstep2 : Ld * (1 / C₀) = Ld / C₀ := by rw [mul_one_div]
      rw [hstep2] at hstep
      have hstep3 : Ld / C₀ ≤ δ / 2 := by
        rw [div_le_iff₀ hCpos]
        linarith [hCLdδ]
      have hhalf : δ / 2 < δ := by linarith
      linarith

end Hilbert16.OneRateLayers

