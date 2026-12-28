import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
/-!
# Motion of the ordinary data and of the late scales on small complex balls
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A function analytic on a set containing a compact closed ball is Lipschitz on that ball. -/
private theorem analytic_lipschitz_on_closedBall_local {β : Type*} [NormedAddCommGroup β]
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

/- Proof sketch. As `additivePoint_motion_from_band` (`PrefixValues.lean`, proved) and
`layerLatePoint_motion` (`OneRateLayers/Pending/LatePointMotion.lean`, proved), for the chart
extension `E := additiveChartExtension G` and `ρ := additiveOrdRadius X G`. The ball
`ball (complexify b) (4ρ)` lies in `additiveOrdTarget X G` (`ball_four_additiveOrdRadius_subset`),
where the backgrounds `E.background · l` and the geometric factors `additiveGeomFactor hmodel X G t`
are analytic (repeat the proofs of `analyticOnNhd_additiveGeomScalarFactor` and
`analyticOnNhd_additiveGeomBlockFactor` with the target in place of `additiveGeomOrdDomain`, or use
them on `ball (2ρ)` with a Cauchy derivative bound on the compact `closedBall (7ρ/4)`); so they are
`L`-Lipschitz on `ball (complexify b) (3ρ/2)` (`exists_lipschitz_on_double_ball_local`, or
`Convex.norm_image_sub_le_of_norm_fderiv_le`). The ordinary and free parts move by at most
`‖x - x₀‖`. With `Sc := ∑ u, ∑ l, |F.coefficient u l|` take
`C₀ := max 1 (2 / ρ) + 4 (1 + Sc) (L + 1) + L + 1`; if `‖x - x₀‖ < ε / (C₀ W)^(m+1)` then
`‖x - x₀‖ < ρ / 2` (ordinary part in `ball (3ρ/2)`), the factors move by `≤ L ‖x - x₀‖ ≤ ε`, and
`flagScaleVector_perturb_local` (`PrefixValues.lean`) with `δ' := (L + 1) ‖x - x₀‖` bounds the motion
of the scales from node `j` on by `δ' (4 (1 + Sc) W)^m ≤ ε` (for `j ≥ m` the scale clauses are
vacuous). Source: `07-regular.tex:528–557`. -/
/-- On complex balls of radius `ε (C₀ W)^{-(m+1)}` about a point whose ordinary part lies in the
ordinary ball and whose scales from node `j` on are bounded by `W`, the ordinary part stays in the
ball of radius `3/2` of it and moves by at most `ε`, and the scales from node `j` on and the
geometric factors move by at most `ε`. Source: `07-regular.tex:528–557`. -/
theorem additiveGeom_point_motion (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (j : ℕ) (W ε : ℝ), 1 ≤ W → 0 < ε → ε ≤ 1 →
      ∀ x₀ x : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        (∀ l : Fin m, j ≤ l.val → ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ W) →
        ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) →
        complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) ∧
        ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ε ∧
        (∀ l : Fin m, j ≤ l.val → ‖flagScales (additiveChartExtension G) x l -
          flagScales (additiveChartExtension G) x₀ l‖ ≤ ε) ∧
        ∀ t, ‖additiveGeomFactor hmodel X G t (complexOrdinaryPart x) -
          additiveGeomFactor hmodel X G t (complexOrdinaryPart x₀)‖ ≤ ε := by
  classical
  let E : FlagChartExtension D := additiveChartExtension G
  let ρ : ℝ := additiveOrdRadius X G
  have hρ : 0 < ρ := additiveOrdRadius_pos X G
  have hEclosed : Metric.closedBall (complexify b) (3 / 2 * ρ) ⊆ E.domain := by
    intro w hw
    have h := Metric.mem_closedBall.mp hw
    have hb : w ∈ Metric.ball (complexify b) (4 * additiveOrdRadius X G) := by
      rw [Metric.mem_ball]
      dsimp [ρ] at h
      linarith
    exact (ball_four_additiveOrdRadius_subset X G hb).1.1.1.1.1
  have hFclosed : Metric.closedBall (complexify b) (3 / 2 * ρ) ⊆ additiveGeomOrdDomain X G := by
    intro w hw
    have h := Metric.mem_closedBall.mp hw
    simp only [additiveGeomOrdDomain, Metric.mem_ball]
    dsimp [ρ] at h
    linarith
  choose Lb hLb using fun l : Fin m =>
    analytic_lipschitz_on_closedBall_local (n := n) (b := b)
      (f := fun w => E.background w l) (E.background_analytic l) hEclosed
  choose Lf hLf using fun t : Fin (5 + 6 * m) =>
    analytic_lipschitz_on_closedBall_local (n := n) (b := b)
      (f := additiveGeomFactor hmodel X G t)
      (analyticOnNhd_additiveGeomFactor hmodel X G t) hFclosed
  let L : ℝ := (∑ l : Fin m, Lb l) + ∑ t : Fin (5 + 6 * m), Lf t
  have hL_nn : 0 ≤ L := by
    have h1 : 0 ≤ ∑ l : Fin m, Lb l := Finset.sum_nonneg fun l _ => (hLb l).1
    have h2 : 0 ≤ ∑ t : Fin (5 + 6 * m), Lf t := Finset.sum_nonneg fun t _ => (hLf t).1
    dsimp [L]
    linarith
  have hLb_le : ∀ l : Fin m, Lb l ≤ L := by
    intro l
    have h1 : Lb l ≤ ∑ q : Fin m, Lb q :=
      Finset.single_le_sum (f := Lb) (fun q _ => (hLb q).1) (Finset.mem_univ l)
    have h2 : 0 ≤ ∑ t : Fin (5 + 6 * m), Lf t := Finset.sum_nonneg fun t _ => (hLf t).1
    dsimp [L]
    linarith
  have hLf_le : ∀ t : Fin (5 + 6 * m), Lf t ≤ L := by
    intro t
    have h1 : Lf t ≤ ∑ q : Fin (5 + 6 * m), Lf q :=
      Finset.single_le_sum (f := Lf) (fun q _ => (hLf q).1) (Finset.mem_univ t)
    have h2 : 0 ≤ ∑ l : Fin m, Lb l := Finset.sum_nonneg fun l _ => (hLb l).1
    dsimp [L]
    linarith
  let Sc : ℝ := ∑ u : Fin m, ∑ l : Fin m, |F.coefficient u l|
  have hSc_nn : 0 ≤ Sc :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  let C₀ : ℝ := max 1 (2 / ρ) + 4 * (1 + Sc) * (L + 1) + L + 1
  have h4_nn : 0 ≤ 4 * (1 + Sc) * (L + 1) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hmax_nn : 0 ≤ max 1 (2 / ρ) := le_trans zero_le_one (le_max_left _ _)
  have hC₀1 : 1 ≤ C₀ := by
    have h1 : 1 ≤ max 1 (2 / ρ) := le_max_left _ _
    dsimp [C₀]
    linarith
  have hC₀ρ : 2 / ρ ≤ C₀ := by
    have h1 : 2 / ρ ≤ max 1 (2 / ρ) := le_max_right _ _
    dsimp [C₀]
    linarith
  have hC₀L : L ≤ C₀ := by
    dsimp [C₀]
    linarith
  have hC₀L1 : L + 1 ≤ C₀ := by
    dsimp [C₀]
    linarith
  have hC₀4 : 4 * (1 + Sc) * (L + 1) ≤ C₀ := by
    dsimp [C₀]
    linarith
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀1
  refine ⟨C₀, hC₀1, ?_⟩
  intro j W ε hW hε hε1 x₀ x hx₀ hZ hx
  let w : ComplexSpace n := complexOrdinaryPart x
  let w₀ : ComplexSpace n := complexOrdinaryPart x₀
  have hordcoord : ∀ q : Fin n, ‖w q - w₀ q‖ ≤ ‖x - x₀‖ := by
    intro q
    have h := norm_le_pi_norm (x - x₀) (Fin.castAdd k q)
    simpa [w, w₀, complexOrdinaryPart, Pi.sub_apply] using h
  have hordnorm : ‖w - w₀‖ ≤ ‖x - x₀‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hordcoord
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have hbase1 : 1 ≤ C₀ * W := one_le_mul_of_one_le_of_one_le hC₀1 hW
  have hCW_pos : 0 < C₀ * W := mul_pos hC₀pos hW_pos
  have hCW : C₀ ≤ C₀ * W := by
    calc C₀ = C₀ * 1 := by ring
      _ ≤ C₀ * W := by gcongr
  have hden_ge : C₀ ≤ (C₀ * W) ^ (m + 1) := by
    have h2 : C₀ * W ≤ (C₀ * W) ^ (m + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_left hCW_pos.le (one_le_pow₀ hbase1)
    linarith
  have hD_pos : 0 < (C₀ * W) ^ (m + 1) := pow_pos hCW_pos _
  have hQpow_nn : 0 ≤ (4 * (1 + Sc) * W) ^ m :=
    pow_nonneg (by nlinarith [hSc_nn, hW]) m
  have hD1 : 1 ≤ (C₀ * W) ^ (m + 1) := one_le_pow₀ hbase1
  have hxεC₀ : ‖x - x₀‖ ≤ ε / C₀ :=
    le_of_lt (lt_of_lt_of_le hx (div_le_div_of_nonneg_left hε.le hC₀pos hden_ge))
  have hinv_le : 1 / C₀ ≤ ρ / 2 := by
    rw [div_le_iff₀ hC₀pos]
    have h2 : 2 ≤ C₀ * ρ := (div_le_iff₀ hρ).mp hC₀ρ
    nlinarith
  have hsmallρ : ‖x - x₀‖ < ρ / 2 := by
    refine lt_of_lt_of_le hx (le_trans ?_ hinv_le)
    calc ε / (C₀ * W) ^ (m + 1) ≤ 1 / (C₀ * W) ^ (m + 1) :=
          div_le_div_of_nonneg_right hε1 hD_pos.le
      _ ≤ 1 / C₀ := one_div_le_one_div_of_le hC₀pos hden_ge
  have hord_lt : ‖w - w₀‖ < ρ / 2 := lt_of_le_of_lt hordnorm hsmallρ
  have hordε : ‖w - w₀‖ ≤ ε := by
    refine le_trans hordnorm ?_
    calc ‖x - x₀‖ ≤ ε / (C₀ * W) ^ (m + 1) := hx.le
      _ ≤ ε / 1 := div_le_div_of_nonneg_left hε.le zero_lt_one hD1
      _ = ε := by ring
  have hw₀_ball : w₀ ∈ Metric.ball (complexify b) ρ := by simpa [w₀, ρ] using hx₀
  have hw_ball : w ∈ Metric.ball (complexify b) (3 / 2 * ρ) := by
    rw [Metric.mem_ball]
    have h1 : dist w₀ (complexify b) < ρ := Metric.mem_ball.mp hw₀_ball
    have h2 : dist w w₀ < ρ / 2 := by
      rw [dist_eq_norm]
      exact hord_lt
    calc dist w (complexify b) ≤ dist w w₀ + dist w₀ (complexify b) := dist_triangle _ _ _
      _ < ρ / 2 + ρ := by linarith
      _ = 3 / 2 * ρ := by ring
  have hw_closed : w ∈ Metric.closedBall (complexify b) (3 / 2 * ρ) :=
    Metric.ball_subset_closedBall hw_ball
  have hw₀_closed : w₀ ∈ Metric.closedBall (complexify b) (3 / 2 * ρ) := by
    rw [Metric.mem_closedBall]
    have h1 : dist w₀ (complexify b) < ρ := Metric.mem_ball.mp hw₀_ball
    linarith
  have hfacmove : ∀ t : Fin (5 + 6 * m),
      ‖additiveGeomFactor hmodel X G t w - additiveGeomFactor hmodel X G t w₀‖ ≤ ε := by
    intro t
    have hlip := (hLf t).2 w hw_closed w₀ hw₀_closed
    calc ‖additiveGeomFactor hmodel X G t w - additiveGeomFactor hmodel X G t w₀‖
      _ ≤ Lf t * ‖w - w₀‖ := hlip
      _ ≤ L * ‖x - x₀‖ := mul_le_mul (hLf_le t) hordnorm (norm_nonneg _) hL_nn
      _ ≤ L * (ε / C₀) := mul_le_mul_of_nonneg_left hxεC₀ hL_nn
      _ = ε * (L / C₀) := by ring
      _ ≤ ε * 1 := by
          have h2 : L / C₀ ≤ 1 := (div_le_one hC₀pos).2 hC₀L
          exact mul_le_mul_of_nonneg_left h2 hε.le
      _ = ε := by ring
  have hδ'_nn : 0 ≤ (L + 1) * ‖x - x₀‖ := mul_nonneg (by linarith) (norm_nonneg _)
  have hδQ_le : ((L + 1) * ‖x - x₀‖) * (4 * (1 + Sc) * W) ^ m ≤ ε := by
    have h4le : 4 * (1 + Sc) ≤ C₀ := by
      have h1 : 4 * (1 + Sc) ≤ 4 * (1 + Sc) * (L + 1) := by
        have hcoef : 1 ≤ L + 1 := by linarith
        calc 4 * (1 + Sc) = 4 * (1 + Sc) * 1 := by ring
          _ ≤ 4 * (1 + Sc) * (L + 1) := by gcongr
      linarith
    have hQle : 4 * (1 + Sc) * W ≤ C₀ * W := mul_le_mul_of_nonneg_right h4le (by linarith)
    have hQm : (4 * (1 + Sc) * W) ^ m ≤ (C₀ * W) ^ m :=
      pow_le_pow_left₀ (by nlinarith [hSc_nn, hW]) hQle m
    have hstep : ((L + 1) * ‖x - x₀‖) * (4 * (1 + Sc) * W) ^ m ≤
        ((L + 1) * (ε / (C₀ * W) ^ (m + 1))) * (C₀ * W) ^ m :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx.le (by linarith)) hQm hQpow_nn
        (mul_nonneg (by linarith) (div_nonneg hε.le hD_pos.le))
    have hkey : ((L + 1) * (ε / (C₀ * W) ^ (m + 1))) * (C₀ * W) ^ m =
        ε * ((L + 1) / (C₀ * W)) := by
      rw [pow_succ]
      field_simp
    rw [hkey] at hstep
    have hL1 : L + 1 ≤ C₀ * W := by
      calc L + 1 ≤ C₀ := hC₀L1
        _ ≤ C₀ * W := hCW
    have hfrac : (L + 1) / (C₀ * W) ≤ 1 := (div_le_one hCW_pos).2 hL1
    calc ((L + 1) * ‖x - x₀‖) * (4 * (1 + Sc) * W) ^ m
        ≤ ε * ((L + 1) / (C₀ * W)) := hstep
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hfrac hε.le
      _ = ε := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [w, ρ] using hw_ball
  · simpa [w, w₀] using hordε
  · intro l hl
    have hjm : j < m := lt_of_le_of_lt hl l.isLt
    let jf : Fin m := ⟨j, hjm⟩
    have hjf : jf.val = j := rfl
    have hZ' : ∀ l' : Fin m, jf ≤ l' →
        ‖flagScaleVector F (E.background w₀) (complexFreePart x₀) l'‖ ≤ W := by
      intro l' hl'
      have h1 : j ≤ l'.val := by
        have h2 := Fin.le_def.mp hl'
        simpa [hjf] using h2
      simpa [flagScales, E, w₀] using hZ l' h1
    have hB' : ∀ l' : Fin m, ‖E.background w l' - E.background w₀ l'‖ ≤ (L + 1) * ‖x - x₀‖ := by
      intro l'
      have hlip := (hLb l').2 w hw_closed w₀ hw₀_closed
      have h1 : Lb l' ≤ L + 1 := by linarith [hLb_le l']
      calc ‖E.background w l' - E.background w₀ l'‖ ≤ Lb l' * ‖w - w₀‖ := hlip
        _ ≤ (L + 1) * ‖x - x₀‖ :=
            mul_le_mul h1 hordnorm (norm_nonneg _) (by linarith)
    have hX' : ∀ l' : Fin k, jf ≤ F.freeNode l' →
        ‖complexFreePart x l' - complexFreePart x₀ l'‖ ≤ (L + 1) * ‖x - x₀‖ := by
      intro l' _
      have hcoord : ‖complexFreePart x l' - complexFreePart x₀ l'‖ ≤ ‖x - x₀‖ := by
        have h := norm_le_pi_norm (x - x₀) (Fin.natAdd n l')
        simpa [complexFreePart, Pi.sub_apply] using h
      calc ‖complexFreePart x l' - complexFreePart x₀ l'‖ ≤ ‖x - x₀‖ := hcoord
        _ = 1 * ‖x - x₀‖ := (one_mul _).symm
        _ ≤ (L + 1) * ‖x - x₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hsmallpert : ((L + 1) * ‖x - x₀‖) * (4 * (1 + Sc) * W) ^ m ≤ 1 :=
      le_trans hδQ_le hε1
    have hpert := flagScaleVector_perturb_local (F := F) jf hW hδ'_nn hZ' hB' hX' hsmallpert
    have hconv : flagScales E x l - flagScales E x₀ l =
        flagScaleVector F (E.background w) (complexFreePart x) l -
          flagScaleVector F (E.background w₀) (complexFreePart x₀) l := by
      simp [flagScales, w, w₀]
    rw [hconv]
    exact le_trans (hpert l (Fin.le_def.mpr (by simpa [hjf] using hl))) hδQ_le
  · intro t
    simpa [w, w₀] using hfacmove t

end Hilbert16.AdditiveA
