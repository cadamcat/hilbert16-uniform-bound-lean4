import Mathlib.Analysis.Complex.TaylorSeries
import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.JetSliceAnalytic
/-!
# Taylor slices in the last variable
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private def sliceDirDeriv {n : ℕ} (g : ComplexSpace n × ℂ → ℂ) : ℕ → (ComplexSpace n × ℂ → ℂ)
  | 0 => g
  | j + 1 => fun z => fderiv ℂ (sliceDirDeriv g j) z (0, 1)

private lemma sliceDirDeriv_analytic {n : ℕ} {U : Set (ComplexSpace n × ℂ)}
    {g : ComplexSpace n × ℂ → ℂ} (hg : AnalyticOnNhd ℂ g U) (j : ℕ) :
    AnalyticOnNhd ℂ (sliceDirDeriv g j) U := by
  induction j with
  | zero => exact hg
  | succ j ih =>
    exact (ContinuousLinearMap.apply ℂ ℂ ((0 : ComplexSpace n), (1 : ℂ))).comp_analyticOnNhd ih.fderiv

private lemma hasDerivAt_pair_right {n : ℕ} (E : ComplexSpace n) (h : ℂ) :
    HasDerivAt (fun w : ℂ => (E, w)) (0, 1) h :=
  HasDerivAt.prodMk (hasDerivAt_const h E) (hasDerivAt_id h)

private lemma sliceDirDeriv_eq_iteratedDeriv {n : ℕ} {ρ r : ℝ} {g : ComplexSpace n × ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 ρ ×ˢ Metric.ball 0 r))
    {E : ComplexSpace n} (hE : E ∈ Metric.ball 0 ρ) (j : ℕ) :
    ∀ h ∈ Metric.ball (0 : ℂ) r,
      sliceDirDeriv g j (E, h) = iteratedDeriv j (fun w => g (E, w)) h := by
  induction j with
  | zero =>
    intro h _
    simp [sliceDirDeriv, iteratedDeriv_zero]
  | succ j ih =>
    intro h hh
    have h_open : IsOpen (Metric.ball (0 : ℂ) r) := Metric.isOpen_ball
    have h_nhd : Metric.ball (0 : ℂ) r ∈ nhds h := h_open.mem_nhds hh
    have h_eq_on : Filter.EventuallyEq (nhds h) (fun w => sliceDirDeriv g j (E, w))
        (fun w => iteratedDeriv j (fun w => g (E, w)) w) :=
      Filter.eventually_of_mem h_nhd (fun w hw => ih w hw)
    have h_deriv_eq := Filter.EventuallyEq.deriv_eq h_eq_on
    rw [iteratedDeriv_succ, ← h_deriv_eq]
    have h_an : AnalyticAt ℂ (sliceDirDeriv g j) (E, h) :=
      sliceDirDeriv_analytic hg j (E, h) ⟨hE, hh⟩
    have h_diff : HasFDerivAt (sliceDirDeriv g j) (fderiv ℂ (sliceDirDeriv g j) (E, h)) (E, h) :=
      h_an.differentiableAt.hasFDerivAt
    have h_comp : HasDerivAt (fun w => sliceDirDeriv g j (E, w))
        (fderiv ℂ (sliceDirDeriv g j) (E, h) (0, 1)) h :=
      h_diff.comp_hasDerivAt h (hasDerivAt_pair_right E h)
    exact h_comp.deriv.symm

private lemma slice_taylor_analytic {n : ℕ} {ρ r : ℝ} (hr : 0 < r) {g : ComplexSpace n × ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 ρ ×ˢ Metric.ball 0 r)) (j : ℕ) :
    AnalyticOnNhd ℂ (fun E => iteratedDeriv j (fun h => g (E, h)) 0 / (j.factorial : ℂ))
      (Metric.ball 0 ρ) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := by simpa using hr
  have h_dir := sliceDirDeriv_analytic hg j
  let ι := ContinuousLinearMap.inl ℂ (ComplexSpace n) ℂ
  have h_comp := h_dir.compContinuousLinearMap (u := ι)
  have h_sub : Metric.ball (0 : ComplexSpace n) ρ ⊆ ι ⁻¹' (Metric.ball 0 ρ ×ˢ Metric.ball 0 r) := by
    intro E hE
    simp [ι, hE, h0]
  have h_an : AnalyticOnNhd ℂ (fun E => sliceDirDeriv g j (E, 0)) (Metric.ball 0 ρ) :=
    h_comp.mono h_sub
  have h_eq : (Metric.ball (0 : ComplexSpace n) ρ).EqOn
      (fun E => sliceDirDeriv g j (E, 0))
      (fun E => iteratedDeriv j (fun h => g (E, h)) 0) := by
    intro E hE
    exact sliceDirDeriv_eq_iteratedDeriv hg hE j 0 h0
  have h_an2 : AnalyticOnNhd ℂ (fun E => iteratedDeriv j (fun h => g (E, h)) 0)
      (Metric.ball 0 ρ) :=
    AnalyticOnNhd.congr Metric.isOpen_ball h_an h_eq
  exact h_an2.div_const

private lemma one_variable_cauchy_bound {r M : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r))
    (hM : ∀ h ∈ Metric.ball (0 : ℂ) r, ‖f h‖ ≤ M) (j : ℕ) :
    ‖iteratedDeriv j f 0 / (j.factorial : ℂ)‖ ≤ M / r ^ j := by
  have hr_pow : r ^ j ≠ 0 := pow_ne_zero j (ne_of_gt hr)
  have hcont : ContinuousAt (fun R => (j.factorial : ℝ) * M / R ^ j) r :=
    continuousAt_const.div (continuousAt_id.pow j) hr_pow
  have h_tendsto : Filter.Tendsto (fun R => (j.factorial : ℝ) * M / R ^ j)
      (nhdsWithin r (Iio r)) (nhds ((j.factorial : ℝ) * M / r ^ j)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h_Ioo : Ioo 0 r ∈ nhdsWithin r (Iio r) := Ioo_mem_nhdsLT hr
  have h_le_on : ∀ R ∈ Ioo 0 r, ‖iteratedDeriv j f 0‖ ≤ (j.factorial : ℝ) * M / R ^ j := by
    intro R hR
    have hR_pos : 0 < R := hR.1
    have hR_lt : R < r := hR.2
    have h_sub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 r :=
      Metric.closedBall_subset_ball hR_lt
    have hf_diff : DiffContOnCl ℂ f (Metric.ball 0 R) :=
      hf.differentiableOn.diffContOnCl_ball h_sub
    have hC : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ M := by
      intro z hz
      have hz_norm : ‖z‖ = R := by simpa [Metric.mem_sphere] using hz
      have hz_ball : z ∈ Metric.ball (0 : ℂ) r := by
        simpa [Metric.mem_ball, hz_norm] using hR_lt
      exact hM z hz_ball
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR_pos hf_diff hC
  have h_eventually : ∀ᶠ R in nhdsWithin r (Iio r),
      ‖iteratedDeriv j f 0‖ ≤ (j.factorial : ℝ) * M / R ^ j :=
    Filter.eventually_of_mem h_Ioo h_le_on
  have h_cauchy : ‖iteratedDeriv j f 0‖ ≤ (j.factorial : ℝ) * M / r ^ j :=
    ge_of_tendsto h_tendsto h_eventually
  have hj_pos : 0 < (j.factorial : ℝ) := Nat.cast_pos.mpr j.factorial_pos
  rw [norm_div, Complex.norm_natCast]
  rw [div_le_iff₀ hj_pos]
  calc
    ‖iteratedDeriv j f 0‖ ≤ (j.factorial : ℝ) * M / r ^ j := h_cauchy
    _ = M / r ^ j * (j.factorial : ℝ) := by ring

private lemma slice_analytic {n : ℕ} {ρ r : ℝ} {g : ComplexSpace n × ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 ρ ×ˢ Metric.ball 0 r))
    {E : ComplexSpace n} (hE : E ∈ Metric.ball (0 : ComplexSpace n) ρ) :
    AnalyticOnNhd ℂ (fun h => g (E, h)) (Metric.ball (0 : ℂ) r) :=
  (hg.curry_right (x := E)).mono (fun _ hy => ⟨hE, hy⟩)

private lemma one_variable_taylor_tail {r M : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r))
    (hM : ∀ h ∈ Metric.ball (0 : ℂ) r, ‖f h‖ ≤ M) (J : ℕ) {h : ℂ} (hh : ‖h‖ ≤ r / 2) :
    ‖f h - ∑ j ∈ Finset.range J, iteratedDeriv j f 0 / (j.factorial : ℂ) * h ^ j‖ ≤
      2 * M * (‖h‖ / r) ^ J := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa [Metric.mem_ball] using hr))
  have hh_lt : ‖h‖ < r := hh.trans_lt (half_lt_self hr)
  have hh_ball : h ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball] using hh_lt
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 r) := hf.differentiableOn
  have h_hasSum : HasSum (fun n : ℕ => iteratedDeriv n f 0 / (n.factorial : ℂ) * h ^ n) (f h) := by
    have H := Complex.hasSum_taylorSeries_on_ball (c := 0) hf_diff hh_ball
    simp only [sub_zero] at H
    convert H using 1
    ext n
    simp only [smul_eq_mul, div_eq_inv_mul]
    ring
  have h_summable : Summable (fun n : ℕ => iteratedDeriv n f 0 / (n.factorial : ℂ) * h ^ n) :=
    h_hasSum.summable
  have h_split := h_summable.sum_add_tsum_nat_add J
  have h_tsum_eq := h_hasSum.tsum_eq
  have h_tail_eq : f h - ∑ j ∈ Finset.range J, iteratedDeriv j f 0 / (j.factorial : ℂ) * h ^ j =
      ∑' k : ℕ, iteratedDeriv (k + J) f 0 / ((k + J).factorial : ℂ) * h ^ (k + J) := by
    rw [← h_tsum_eq, ← h_split, add_sub_cancel_left]
  rw [h_tail_eq]
  let x := ‖h‖ / r
  have hx_nonneg : 0 ≤ x := div_nonneg (norm_nonneg h) hr.le
  have hx_le_half : x ≤ 1 / 2 := (div_le_iff₀ hr).mpr (by linarith [hh])
  have hx_lt_one : x < 1 := hx_le_half.trans_lt (by norm_num)
  have h_geom := hasSum_geometric_of_lt_one hx_nonneg hx_lt_one
  have h_geom_mul := h_geom.mul_left (M * x ^ J)
  have h_term_bound : ∀ k : ℕ,
      ‖iteratedDeriv (k + J) f 0 / ((k + J).factorial : ℂ) * h ^ (k + J)‖ ≤ (M * x ^ J) * x ^ k := by
    intro k
    rw [norm_mul, norm_pow]
    have hcauchy := one_variable_cauchy_bound hr hf hM (k + J)
    have h_pow_nonneg : 0 ≤ ‖h‖ ^ (k + J) := by positivity
    have h_le := mul_le_mul_of_nonneg_right hcauchy h_pow_nonneg
    have h_id : M / r ^ (k + J) * ‖h‖ ^ (k + J) = (M * x ^ J) * x ^ k := by
      dsimp [x]
      rw [div_mul_eq_mul_div]
      rw [mul_assoc, ← pow_add, add_comm J k, div_pow, mul_div]
    exact h_le.trans_eq h_id
  have h_tsum_bound := tsum_of_norm_bounded h_geom_mul h_term_bound
  have h_half_le : (1 : ℝ) / 2 ≤ 1 - x := by linarith [hx_le_half]
  have h_inv_le : (1 - x)⁻¹ ≤ 2 := by
    have h_pos : (0 : ℝ) < 1 / 2 := by norm_num
    have h_inv := one_div_le_one_div_of_le h_pos h_half_le
    norm_num at h_inv
    exact h_inv
  have h_scale_nonneg : 0 ≤ M * x ^ J := mul_nonneg hM0 (pow_nonneg hx_nonneg J)
  have h_final : (M * x ^ J) * (1 - x)⁻¹ ≤ 2 * M * x ^ J := by
    calc
      (M * x ^ J) * (1 - x)⁻¹ ≤ (M * x ^ J) * 2 :=
        mul_le_mul_of_nonneg_left h_inv_le h_scale_nonneg
      _ = 2 * M * x ^ J := by ring
  exact h_tsum_bound.trans h_final

/- Proof sketch. For fixed `E ∈ ball 0 ρ`, `h ↦ g (E, h)` is analytic on `ball 0 r`; its Taylor series converges there (`Complex.hasSum_taylorSeries_on_ball`), Cauchy's estimate (`Complex.norm_deriv_le…`/`iteratedDeriv` bound on circles of radius `r' < r`, then `r' → r`) gives `‖iteratedDeriv j g_E 0 / j!‖ ≤ M / r ^ j`, and for `‖h‖ ≤ r / 2` the tail is `≤ Σ_{j ≥ J} M (‖h‖/r) ^ j ≤ 2 M (‖h‖/r) ^ J`. Analyticity of the slices in `E`: `iteratedDeriv j (fun h => g (E, h)) 0` is a jet of the jointly analytic `g` (iterated `fderiv` in the direction `(0, 1)`; `ContDiff`/`AnalyticOnNhd.fderiv` and evaluation), as in `analyticOnNhd_jet_slice`. -/
/-- The Taylor slices in the last variable of a bounded holomorphic function on a product of a ball and a disk are holomorphic, obey Cauchy's bound, and the truncated slice expansion has a geometric remainder on the half disk. -/
theorem slice_taylor_bounds {n : ℕ} {ρ r M : ℝ} (hr : 0 < r) {g : ComplexSpace n × ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 ρ ×ˢ Metric.ball 0 r))
    (hM : ∀ Z ∈ Metric.ball (0 : ComplexSpace n) ρ ×ˢ Metric.ball (0 : ℂ) r, ‖g Z‖ ≤ M) :
    (∀ j : ℕ, AnalyticOnNhd ℂ (fun E => iteratedDeriv j (fun h => g (E, h)) 0 / (j.factorial : ℂ))
      (Metric.ball 0 ρ)) ∧
    (∀ j : ℕ, ∀ E ∈ Metric.ball (0 : ComplexSpace n) ρ,
      ‖iteratedDeriv j (fun h => g (E, h)) 0 / (j.factorial : ℂ)‖ ≤ M / r ^ j) ∧
    (∀ J : ℕ, ∀ E ∈ Metric.ball (0 : ComplexSpace n) ρ, ∀ h : ℂ, ‖h‖ ≤ r / 2 →
      ‖g (E, h) - ∑ j ∈ Finset.range J,
          iteratedDeriv j (fun h => g (E, h)) 0 / (j.factorial : ℂ) * h ^ j‖ ≤
        2 * M * (‖h‖ / r) ^ J) := by
  refine ⟨slice_taylor_analytic hr hg, ?_, ?_⟩
  · intro j E hE
    have hf_an := slice_analytic hg hE
    have hf_M : ∀ h ∈ Metric.ball (0 : ℂ) r, ‖(fun w => g (E, w)) h‖ ≤ M := by
      intro h hh
      exact hM (E, h) ⟨hE, hh⟩
    exact one_variable_cauchy_bound hr hf_an hf_M j
  · intro J E hE h hh
    have hf_an := slice_analytic hg hE
    have hf_M : ∀ w ∈ Metric.ball (0 : ℂ) r, ‖(fun w => g (E, w)) w‖ ≤ M := by
      intro w hw
      exact hM (E, w) ⟨hE, hw⟩
    exact one_variable_taylor_tail hr hf_an hf_M J hh

end Hilbert16.OneRateLayers
