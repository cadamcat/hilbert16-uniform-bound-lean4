import Mathlib.Analysis.Complex.TaylorSeries
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.PureMixedSplit
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Taylor truncation of the rectified field in the mixed increment
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem layerResidual_sub_truncated_eq {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (E : ComplexSpace (layerFastDimension S)) (h : ℂ) :
    layerNormalResidual N K J x E h - layerTruncatedResidual N K J x E h =
      R.field ((x.1, x.2.1 + chargeTransform N K J x E h, x.2.2), E) -
        ∑ i ∈ Finset.range (K + 1),
          iteratedDeriv i (fun z => R.field ((x.1, z, x.2.2), E))
            (x.2.1 + chargePureTransform N J x E h) *
            chargeMixedTransform N K J x E h ^ i / (i.factorial : ℂ) := by
  unfold layerNormalResidual layerTruncatedResidual
  ring

private theorem sphere_mem_center_add_real {c : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    c + (r : ℂ) ∈ Metric.sphere c r := by
  rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr]

private theorem complex_taylor_remainder_bound {c : ℂ} {r M : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball c r))
    (hM : ∀ z ∈ Metric.sphere c r, ‖f z‖ ≤ M)
    (K : ℕ) {w : ℂ} (hw : ‖w‖ ≤ r / 2) :
    ‖f (c + w) - ∑ i ∈ Finset.range (K + 1),
        iteratedDeriv i f c * w ^ i / (i.factorial : ℂ)‖ ≤
      (2 * M / r ^ (K + 1)) * ‖w‖ ^ (K + 1) := by
  have hmem_sph : c + (r : ℂ) ∈ Metric.sphere c r := sphere_mem_center_add_real hr.le
  have hM0 : 0 ≤ M := (norm_nonneg (f (c + (r : ℂ)))).trans (hM _ hmem_sph)
  have hw_nonneg : 0 ≤ ‖w‖ := norm_nonneg w
  have hw_lt : ‖w‖ < r := lt_of_le_of_lt hw (by linarith)
  have hmem_ball : c + w ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hw_lt
  have h_taylor := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hmem_ball
  let a : ℕ → ℂ := fun n => (n.factorial : ℂ)⁻¹ * (w ^ n * iteratedDeriv n f c)
  have h_taylor' : HasSum a (f (c + w)) := by
    simpa only [add_sub_cancel_left, smul_eq_mul] using h_taylor
  have ha_eq (n : ℕ) : a n = iteratedDeriv n f c * w ^ n / (n.factorial : ℂ) := by
    dsimp [a]
    ring
  have h_sum_split : HasSum (fun n ↦ a (n + (K + 1))) (f (c + w) - ∑ i ∈ Finset.range (K + 1), a i) := by
    rw [hasSum_nat_add_iff (K + 1)]
    have hcancel : f (c + w) - ∑ i ∈ Finset.range (K + 1), a i + ∑ i ∈ Finset.range (K + 1), a i = f (c + w) :=
      sub_add_cancel _ _
    rwa [hcancel]
  have h_eq_tsum : f (c + w) - ∑ i ∈ Finset.range (K + 1), a i = ∑' n, a (n + (K + 1)) :=
    h_sum_split.tsum_eq.symm
  have h_sum_eq : (∑ i ∈ Finset.range (K + 1), a i) =
      ∑ i ∈ Finset.range (K + 1), iteratedDeriv i f c * w ^ i / (i.factorial : ℂ) :=
    Finset.sum_congr rfl (fun i _ => ha_eq i)
  let b : ℕ → ℝ := fun n ↦ (M / r ^ (K + 1)) * ‖w‖ ^ (K + 1) * (1 / 2 : ℝ) ^ n
  have hb_sum : HasSum b ((2 * M / r ^ (K + 1)) * ‖w‖ ^ (K + 1)) := by
    have hgeom := hasSum_geometric_two.mul_left ((M / r ^ (K + 1)) * ‖w‖ ^ (K + 1))
    have hrew : ((M / r ^ (K + 1)) * ‖w‖ ^ (K + 1)) * 2 = (2 * M / r ^ (K + 1)) * ‖w‖ ^ (K + 1) := by ring
    exact hrew ▸ hgeom
  have ha_le (n : ℕ) : ‖a (n + (K + 1))‖ ≤ b n := by
    set m := n + (K + 1)
    have hm_fact : (m.factorial : ℝ) ≠ 0 := by positivity
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr hf hM
    have hnorm_a : ‖a m‖ = (m.factorial : ℝ)⁻¹ * ‖w‖ ^ m * ‖iteratedDeriv m f c‖ := by
      dsimp [a]
      rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
      ring
    have hbound_m : ‖a m‖ ≤ (M / r ^ m) * ‖w‖ ^ m := by
      rw [hnorm_a]
      have h1 : (m.factorial : ℝ)⁻¹ * ‖w‖ ^ m * ‖iteratedDeriv m f c‖ ≤
          (m.factorial : ℝ)⁻¹ * ‖w‖ ^ m * ((m.factorial : ℝ) * M / r ^ m) := by
        gcongr
      have h2 : (m.factorial : ℝ)⁻¹ * ‖w‖ ^ m * ((m.factorial : ℝ) * M / r ^ m) = (M / r ^ m) * ‖w‖ ^ m := by
        field_simp
      exact h1.trans_eq h2
    have hr_pow : r ^ m = r ^ (K + 1) * r ^ n := by
      dsimp [m]; rw [add_comm, pow_add]
    have hw_pow : ‖w‖ ^ m = ‖w‖ ^ (K + 1) * ‖w‖ ^ n := by
      dsimp [m]; rw [add_comm, pow_add]
    have hdecomp : (M / r ^ m) * ‖w‖ ^ m =
        ((M / r ^ (K + 1)) * ‖w‖ ^ (K + 1)) * (‖w‖ / r) ^ n := by
      rw [hr_pow, hw_pow]
      have hrK_pos : 0 < r ^ (K + 1) := by positivity
      have hrn_pos : 0 < r ^ n := by positivity
      have h1 : M / (r ^ (K + 1) * r ^ n) = (M / r ^ (K + 1)) * (1 / r ^ n) := by ring
      rw [h1]
      calc (M / r ^ (K + 1)) * (1 / r ^ n) * (‖w‖ ^ (K + 1) * ‖w‖ ^ n)
        _ = ((M / r ^ (K + 1)) * ‖w‖ ^ (K + 1)) * (‖w‖ ^ n / r ^ n) := by ring
        _ = ((M / r ^ (K + 1)) * ‖w‖ ^ (K + 1)) * (‖w‖ / r) ^ n := by rw [div_pow]
    have hratio : ‖w‖ / r ≤ 1 / 2 := by
      have h1 : ‖w‖ / r ≤ (r / 2) / r := div_le_div_of_nonneg_right hw hr.le
      have h2 : (r / 2) / r = 1 / 2 := by field_simp
      linarith
    have hratio_nonneg : 0 ≤ ‖w‖ / r := div_nonneg hw_nonneg hr.le
    have hpow_le : (‖w‖ / r) ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ hratio_nonneg hratio n
    have hcoeff_nonneg : 0 ≤ (M / r ^ (K + 1)) * ‖w‖ ^ (K + 1) := by positivity
    have hfinal : ((M / r ^ (K + 1)) * ‖w‖ ^ (K + 1)) * (‖w‖ / r) ^ n ≤
        ((M / r ^ (K + 1)) * ‖w‖ ^ (K + 1)) * (1 / 2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left hpow_le hcoeff_nonneg
    rw [hdecomp] at hbound_m
    exact hbound_m.trans hfinal
  have h_norm := tsum_of_norm_bounded hb_sum ha_le
  have h_eq : f (c + w) - ∑ i ∈ Finset.range (K + 1), iteratedDeriv i f c * w ^ i / (i.factorial : ℂ) =
      ∑' n, a (n + (K + 1)) := by
    rw [← h_sum_eq, h_eq_tsum]
  rw [h_eq]
  exact h_norm


private theorem state_closedBall_mem_domain {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) {J : ℕ} {x : OneRatePoint S.ordinaryDimension}
    {E : ComplexSpace (layerFastDimension S)} {h : ℂ}
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter (2 * N.timeRadius)
      (2 * N.stateRadius) (2 * N.parameterRadius))
    (hE_half : ‖E‖ < R.fastRadius / 2)
    (hTp : ‖chargePureTransform N J x E h‖ ≤ N.stateRadius)
    {z : ℂ} (hz : z ∈ Metric.closedBall (x.2.1 + chargePureTransform N J x E h) (R.stateRadius / 2)) :
    (x.1, z, x.2.2) ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      R.timeRadius R.stateRadius R.parameterRadius ∧
    ‖E‖ < R.fastRadius := by
  have hE_pos := R.fast_positive
  have hE : ‖E‖ < R.fastRadius := lt_of_lt_of_le hE_half (by linarith)
  refine ⟨?_, hE⟩
  rcases hx with ⟨⟨t, ht, h1⟩, h2, h3⟩
  have ht_pos := N.time_positive
  have hs_pos := N.state_positive
  have hp_pos := N.parameter_positive
  have ht_ins := N.time_inside
  have hs_ins := N.state_inside
  have hp_ins := N.parameter_inside
  refine ⟨⟨t, ht, by linarith⟩, ?_, by linarith⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have htri1 : ‖z - (S.base.stateCenter : ℂ)‖ ≤
      ‖z - (x.2.1 + chargePureTransform N J x E h)‖ +
      ‖x.2.1 + chargePureTransform N J x E h - (S.base.stateCenter : ℂ)‖ := by
    have : z - (S.base.stateCenter : ℂ) =
        (z - (x.2.1 + chargePureTransform N J x E h)) +
        (x.2.1 + chargePureTransform N J x E h - (S.base.stateCenter : ℂ)) := by ring
    rw [this]
    exact norm_add_le _ _
  have htri2 : ‖x.2.1 + chargePureTransform N J x E h - (S.base.stateCenter : ℂ)‖ ≤
      ‖x.2.1 - (S.base.stateCenter : ℂ)‖ + ‖chargePureTransform N J x E h‖ := by
    have : x.2.1 + chargePureTransform N J x E h - (S.base.stateCenter : ℂ) =
        (x.2.1 - (S.base.stateCenter : ℂ)) + chargePureTransform N J x E h := by ring
    rw [this]
    exact norm_add_le _ _
  linarith

private theorem analyticAt_field_stateSlice {S : LayerSpec} {R : LayerRectification S}
    (x : OneRatePoint S.ordinaryDimension) (E : ComplexSpace (layerFastDimension S))
    {z : ℂ} (hz : (x.1, z, x.2.2) ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      R.timeRadius R.stateRadius R.parameterRadius)
    (hE : ‖E‖ < R.fastRadius) :
    AnalyticAt ℂ (fun w : ℂ => R.field ((x.1, w, x.2.2), E)) z := by
  have hemb : AnalyticAt ℂ (fun w : ℂ => ((x.1, w, x.2.2), E)) z :=
    (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)).prod analyticAt_const
  exact AnalyticAt.comp (g := R.field) (R.field_analytic ((x.1, z, x.2.2), E) ⟨hz, hE⟩) hemb

private theorem diffContOnCl_field_stateSlice {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) {J : ℕ} (x : OneRatePoint S.ordinaryDimension)
    (E : ComplexSpace (layerFastDimension S)) (h : ℂ)
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter (2 * N.timeRadius)
      (2 * N.stateRadius) (2 * N.parameterRadius))
    (hE_half : ‖E‖ < R.fastRadius / 2)
    (hTp : ‖chargePureTransform N J x E h‖ ≤ N.stateRadius) :
    DiffContOnCl ℂ (fun w : ℂ => R.field ((x.1, w, x.2.2), E))
      (Metric.ball (x.2.1 + chargePureTransform N J x E h) (R.stateRadius / 2)) := by
  set c := x.2.1 + chargePureTransform N J x E h
  set r := R.stateRadius / 2
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => R.field ((x.1, w, x.2.2), E))
      (closure (Metric.ball c r)) := by
    intro z hz
    have hz_closed : z ∈ Metric.closedBall c r := Metric.closure_ball_subset_closedBall hz
    have hmem := state_closedBall_mem_domain N hx hE_half hTp hz_closed
    exact (analyticAt_field_stateSlice x E hmem.1 hmem.2).differentiableAt.differentiableWithinAt
  exact hdiff.diffContOnCl

/- Proof sketch. By `chargeTransform_eq_pure_add_mixed` (the 2-box lies in the 4-box) the two residuals differ only in the field term: `R.field ((s, y + Tp + Tm, η), E) - Σ_{i ≤ K} iteratedDeriv i f (y + Tp) * Tm ^ i / i!` with `f z = R.field ((s, z, η), E)`. With `z₀ = y + Tp`, `‖z₀ - c‖ ≤ 3 N.stateRadius`, the disk of radius `r = R.stateRadius / 2` about `z₀` lies in the state room (`8 * N.stateRadius < R.stateRadius`), where `f` is analytic (`R.field_analytic`; time and parameter of `x` are in `rectBox R` since `8 * N.timeRadius < R.timeRadius` etc.) and bounded by `R.bound` (`R.bounded`). Taylor series on the disk (`Complex.hasSum_taylorSeries_on_ball`) and Cauchy (`Complex.norm_iteratedDeriv_le…` or the derivative estimate on circles): `‖iteratedDeriv i f z₀ / i!‖ ≤ R.bound / r ^ i`. For `‖Tm‖ ≤ N.stateRadius ≤ r / 4`, the tail is `≤ Σ_{i > K} R.bound (‖Tm‖ / r) ^ i ≤ 2 R.bound / r ^ (K + 1) * ‖Tm‖ ^ (K + 1)`. Take `C = 2 * R.bound / (R.stateRadius / 2) ^ (K + 1)`. -/
/-- The normalization residual differs from the truncated residual by the Taylor remainder of the rectified field in the mixed increment, of order `K + 1` in that increment. -/
theorem layerNormalResidual_sub_truncated {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K : ℕ) :
    ∃ C : ℝ, ∀ (J : ℕ) (x : OneRatePoint S.ordinaryDimension)
      (E : ComplexSpace (layerFastDimension S)) (h : ℂ),
      x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter (2 * N.timeRadius)
        (2 * N.stateRadius) (2 * N.parameterRadius) →
      ‖E‖ < R.fastRadius / 2 → ‖E‖ < N.fastRadius →
      ‖chargePureTransform N J x E h‖ ≤ N.stateRadius →
      ‖chargeMixedTransform N K J x E h‖ ≤ N.stateRadius →
      ‖layerNormalResidual N K J x E h - layerTruncatedResidual N K J x E h‖ ≤
        C * ‖chargeMixedTransform N K J x E h‖ ^ (K + 1) := by
  use 2 * R.bound / (R.stateRadius / 2) ^ (K + 1)
  intro J x E h hx hE_half hE_N hTp hTm
  have hx4 : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter (4 * N.timeRadius)
      (4 * N.stateRadius) (4 * N.parameterRadius) := by
    rcases hx with ⟨⟨t, ht, h1⟩, h2, h3⟩
    have := N.time_positive; have := N.state_positive; have := N.parameter_positive
    exact ⟨⟨t, ht, by linarith⟩, by linarith, by linarith⟩
  have hsplit := chargeTransform_eq_pure_add_mixed N K J hx4 hE_N h
  set c := x.2.1 + chargePureTransform N J x E h with hcdef
  set w := chargeMixedTransform N K J x E h with hwdef
  set r := R.stateRadius / 2 with hrdef
  have hr_pos : 0 < r := by dsimp [r]; linarith [R.state_positive]
  have hw_le : ‖w‖ ≤ r / 2 := by
    dsimp [w, r]
    have hs_ins := N.state_inside
    have hs_pos := N.state_positive
    linarith
  have hf_diff : DiffContOnCl ℂ (fun z => R.field ((x.1, z, x.2.2), E)) (Metric.ball c r) :=
    diffContOnCl_field_stateSlice N x E h hx hE_half hTp
  have hf_bound : ∀ z ∈ Metric.sphere c r, ‖R.field ((x.1, z, x.2.2), E)‖ ≤ R.bound := by
    intro z hz
    have hz_closed : z ∈ Metric.closedBall c r := Metric.sphere_subset_closedBall hz
    have hmem := state_closedBall_mem_domain N hx hE_half hTp hz_closed
    exact R.bounded (x.1, z, x.2.2) E hmem.1 hmem.2
  have hrem := complex_taylor_remainder_bound hr_pos hf_diff hf_bound K hw_le
  have hres := layerResidual_sub_truncated_eq N K J x E h
  rw [hsplit] at hres
  have harg : x.2.1 + (chargePureTransform N J x E h + chargeMixedTransform N K J x E h) = c + w := by
    dsimp [c, w]; ring
  rw [harg] at hres
  rw [hres]
  exact hrem


end Hilbert16.OneRateLayers
