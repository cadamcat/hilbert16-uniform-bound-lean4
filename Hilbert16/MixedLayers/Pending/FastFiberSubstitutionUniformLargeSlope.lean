import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastInputNorm
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastRoomGap
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.CompositionSeries
import Hilbert16.MixedLayers.Pending.ExpWeightSum
import Hilbert16.MixedLayers.Pending.FastBetaLargeSlope
import Hilbert16.MixedLayers.Pending.FastFiberDiffLargeSlope
import Hilbert16.MixedLayers.Pending.FastFiberUniformLargeSlope
import Hilbert16.MixedLayers.Pending.FastInputLargeSlope
import Hilbert16.MixedLayers.Pending.SnormAdd
import Hilbert16.MixedLayers.Pending.SnormCoeff
import Hilbert16.MixedLayers.Pending.SnormCongr
import Hilbert16.MixedLayers.Pending.SnormLeCoeff
import Hilbert16.MixedLayers.Pending.SnormMul
import Hilbert16.MixedLayers.Pending.SnormPow
import Hilbert16.MixedLayers.Pending.VcompTrunc
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

/-- Cauchy estimate for a finite weighted family of scalar functions: if the weighted sum of the values is at most
`C` on the circle of radius `ρ` inside the disc of holomorphy, then the weighted sum of the absolute `j`-th Taylor
coefficients at the centre is at most `j! C / ρ^j`. -/
private theorem fsub_taylor_weighted_le {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (wt : ι → ℝ)
    (hwt : ∀ i, 0 ≤ wt i) {r ρ C : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hC0 : 0 ≤ C) (j : ℕ)
    (hdiff : ∀ i ∈ s, DifferentiableOn ℂ (f i) (Metric.ball 0 r))
    (hC : ∀ z : ℂ, ‖z‖ ≤ ρ → ∑ i ∈ s, wt i * ‖f i z‖ ≤ C) :
    ∑ i ∈ s, wt i * ‖iteratedDeriv j (f i) 0‖ ≤ (j.factorial : ℝ) * C / ρ ^ j := by
  classical
  set a : ι → ℂ := fun i => iteratedDeriv j (f i) 0 with ha
  have hnorm : ∀ i, ‖(wt i : ℂ) * a i‖ = wt i * ‖a i‖ := fun i => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwt i)]
  set ε : ι → ℂ := fun i => if (wt i : ℂ) * a i = 0 then 1 else
    (starRingEnd ℂ) ((wt i : ℂ) * a i) / ((‖(wt i : ℂ) * a i‖ : ℝ) : ℂ) with hεdef
  have hεn : ∀ i, ‖ε i‖ = 1 := by
    intro i
    by_cases hz : (wt i : ℂ) * a i = 0
    · simp only [hεdef, if_pos hz, norm_one]
    · have hn : ‖(wt i : ℂ) * a i‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      simp only [hεdef, if_neg hz, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self hn
  have hεb : ∀ i, ε i * ((wt i : ℂ) * a i) = ((wt i * ‖a i‖ : ℝ) : ℂ) := by
    intro i
    by_cases hz : (wt i : ℂ) * a i = 0
    · have h0 : wt i * ‖a i‖ = 0 := by rw [← hnorm i, hz, norm_zero]
      simp [hεdef, hz, h0]
    · have hn : ((‖(wt i : ℂ) * a i‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.mpr hz
      simp only [hεdef, if_neg hz]
      rw [div_mul_eq_mul_div, Complex.conj_mul', ← hnorm i, pow_two, mul_div_assoc, div_self hn, mul_one]
  set g : ℂ → ℂ := fun z => ∑ i ∈ s, ε i * ((wt i : ℂ) * f i z) with hg
  have hsum : g = ∑ i ∈ s, fun z => ε i * ((wt i : ℂ) * f i z) := by
    funext z
    simp [hg, Finset.sum_apply]
  have hgdiff : DifferentiableOn ℂ g (Metric.ball 0 r) := by
    rw [hsum]
    exact DifferentiableOn.sum fun i hi => ((hdiff i hi).const_mul (wt i : ℂ)).const_mul (ε i)
  have hr : (0 : ℝ) < r := lt_trans hρ hρr
  have hca : ∀ i ∈ s, ContDiffAt ℂ j (f i) 0 := fun i hi =>
    ((hdiff i hi).contDiffOn Metric.isOpen_ball).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hconst : ∀ (c : ℂ) (h : ℂ → ℂ), ContDiffAt ℂ j h 0 →
      iteratedDeriv j (fun z => c * h z) 0 = c * iteratedDeriv j h 0 :=
    fun c h hh => iteratedDeriv_const_mul c hh
  have hgder : iteratedDeriv j g 0 = ∑ i ∈ s, ε i * ((wt i : ℂ) * a i) := by
    have hcd : ∀ i ∈ s, ContDiffAt ℂ j (fun z => ε i * ((wt i : ℂ) * f i z)) 0 := fun i hi =>
      contDiffAt_const.mul (contDiffAt_const.mul (hca i hi))
    rw [hsum, iteratedDeriv_sum hcd]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hconst (ε i) (fun z => (wt i : ℂ) * f i z) (contDiffAt_const.mul (hca i hi)),
      hconst (wt i : ℂ) (f i) (hca i hi)]
  have hball : DiffContOnCl ℂ g (Metric.ball 0 ρ) :=
    ⟨hgdiff.mono (Metric.ball_subset_ball hρr.le),
      hgdiff.continuousOn.mono ((Metric.closure_ball_subset_closedBall).trans (Metric.closedBall_subset_ball hρr))⟩
  have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖g z‖ ≤ C := by
    intro z hz
    have hz' : ‖z‖ ≤ ρ := by
      rw [mem_sphere_zero_iff_norm] at hz
      exact hz.le
    refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun i _ => le_of_eq ?_) (hC z hz'))
    rw [norm_mul, norm_mul, hεn i, Complex.norm_real, Real.norm_of_nonneg (hwt i), one_mul]
  have hcau := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hρ hball hsph
  rw [hgder] at hcau
  have key : ∑ i ∈ s, wt i * ‖a i‖ = ‖∑ i ∈ s, ε i * ((wt i : ℂ) * a i)‖ := by
    rw [Finset.sum_congr rfl fun i _ => hεb i, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hwt i) (norm_nonneg _))]
  rw [key]
  exact hcau

/-- The norm of a single weighted coefficient is the extended weight of the fast index. -/
private theorem fsub_term_eq {n : ℕ} (w : ℝ≥0) (s : FastSeries n) (d : Fin n →₀ ℕ) :
    (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) * expWeight w d =
      ENNReal.ofReal ((w : ℝ) ^ additiveFastDegree (⇑d) * ‖cf s ⇑d‖) := by
  have hc : cf s ⇑d = MvPowerSeries.coeff d s := by
    simp [cf]
  have hw' : ENNReal.ofReal (w : ℝ) = (w : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  have hn' : ENNReal.ofReal ‖MvPowerSeries.coeff d s‖ = (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) := by
    rw [← coe_nnnorm, ENNReal.ofReal_coe_nnreal]
  rw [hc, expWeight, ENNReal.ofReal_mul (pow_nonneg (NNReal.coe_nonneg w) _),
    ENNReal.ofReal_pow (NNReal.coe_nonneg w), hw', hn', mul_comm]

/-- A coefficient bound over every finite set of fast indices in `T` gives the snorm bound. -/
private theorem fsub_snorm_le_of_finset {n : ℕ} (T : Set (Fin n → ℕ)) (w : ℝ≥0) (s : FastSeries n)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ F : Finset (Fin n →₀ ℕ), (∀ d ∈ F, ⇑d ∈ T) →
      ∑ d ∈ F, (w : ℝ) ^ additiveFastDegree (⇑d) * ‖cf s ⇑d‖ ≤ C) :
    snorm T w s ≤ ENNReal.ofReal C := by
  classical
  unfold snorm
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  have hterm : ∀ d ∈ F, {d : Fin n →₀ ℕ | ⇑d ∈ T}.indicator
      (fun d => (‖MvPowerSeries.coeff d s‖₊ : ℝ≥0∞) * expWeight w d) d =
      ENNReal.ofReal (if ⇑d ∈ T then (w : ℝ) ^ additiveFastDegree (⇑d) * ‖cf s ⇑d‖ else 0) := by
    intro d _
    by_cases hd : ⇑d ∈ T
    · rw [Set.indicator_of_mem (show d ∈ {d : Fin n →₀ ℕ | ⇑d ∈ T} from hd), if_pos hd, fsub_term_eq]
    · rw [Set.indicator_of_notMem (show d ∉ {d : Fin n →₀ ℕ | ⇑d ∈ T} from hd), if_neg hd,
        ENNReal.ofReal_zero]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg]
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.sum_filter]
    exact h _ fun d hd => (Finset.mem_filter.mp hd).2
  · intro d _
    split_ifs
    · exact mul_nonneg (pow_nonneg w.2 _) (norm_nonneg _)
    · exact le_rfl

/-- The weighted coefficient sum over a finite set of fast indices in `T` is bounded by the snorm. -/
private theorem fsub_finset_le_of_snorm {n : ℕ} (T : Set (Fin n → ℕ)) (w : ℝ≥0) (s : FastSeries n)
    {C : ℝ} (hC : 0 ≤ C) (h : snorm T w s ≤ ENNReal.ofReal C) (F : Finset (Fin n →₀ ℕ))
    (hF : ∀ d ∈ F, ⇑d ∈ T) :
    ∑ d ∈ F, (w : ℝ) ^ additiveFastDegree (⇑d) * ‖cf s ⇑d‖ ≤ C := by
  classical
  have hsum : ∑ d ∈ F, ENNReal.ofReal ((w : ℝ) ^ additiveFastDegree (⇑d) * ‖cf s ⇑d‖) ≤
      ENNReal.ofReal C := by
    refine le_trans ?_ h
    unfold snorm
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun d hd => ?_)) (ENNReal.sum_le_tsum F)
    rw [Set.indicator_of_mem (show d ∈ {d : Fin n →₀ ℕ | ⇑d ∈ T} from hF d hd), fsub_term_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg] at hsum
  · exact (ENNReal.ofReal_le_ofReal_iff hC).mp hsum
  · intro d _
    exact mul_nonneg (pow_nonneg w.2 _) (norm_nonneg _)

/-- The snorm of a finite sum is at most the sum of the snorms. -/
private theorem fsub_snorm_sum_le {n : ℕ} (T : Set (Fin n → ℕ)) (w : ℝ≥0) {ι : Type*} (s : Finset ι)
    (a : ι → FastSeries n) : snorm T w (∑ i ∈ s, a i) ≤ ∑ i ∈ s, snorm T w (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [snorm]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (snorm_add_le T w _ _).trans (add_le_add le_rfl ih)

/-- The balanced detuning is bounded coefficientwise by the constant term of the input right side at large slope.
On balanced indices this is the balanced case of the identity `fastInput_coeff_eq_large_slope` at degree zero;
elsewhere the detuning vanishes. -/
private theorem fsub_beta_coeff_le (S : MixedSpec) {c : ℂ} (hc : 0 < ‖c‖)
    {η : ComplexSpace S.ordinaryDimension} {D : ℕ} (hD : 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖)
    {μ : MixedFastIndex S} (hμ : additiveFastDegree μ ≤ D) :
    ‖fastBeta S μ (c, 0, η)‖ ≤ ‖cf (PowerSeries.coeff 0 (inputRhsSer S (c, 0, η))) μ‖ := by
  by_cases hb : μ ≠ 0 ∧ mixedChartImbalance S μ = 0
  · have heq := fastInput_coeff_eq_large_slope S hc hD (η := η) hμ 0
    rw [hb.2, if_pos (rfl : (0 : ℕ) = 0), Rat.cast_zero, Nat.cast_zero, zero_mul, sub_zero, zero_mul] at heq
    have hB : fastBeta S μ (c, 0, η) = cf (PowerSeries.coeff 0 (inputRhsSer S (c, 0, η))) μ := by
      linear_combination -heq
    exact (congrArg (fun x : ℂ => ‖x‖) hB).le
  · have h0 : fastBeta S μ (c, 0, η) = 0 := by
      simp only [fastBeta, if_neg hb]
    rw [h0, norm_zero]
    exact norm_nonneg _

/-- At a large complex slope an output fiber with the balanced detuning substituted has a weighted bound on the fast
indices of bounded degree, with no sector condition on the slope; the slope threshold does not depend on the order.
Source: `08-mixed.tex:918–927,1094–1118`. -/
theorem fastFiberSubstitution_norm_le_of_large_slope_uniform (S : MixedSpec) (h : S.damped = true)
    (w : ℝ) (hw0 : 0 ≤ w) (hw : 4 * w ≤ S.profileRadius) :
    ∃ L : ℝ, ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ComplexSpace S.ordinaryDimension,
      ‖η - complexify S.parameterCenter‖ < S.parameterRadius →
      ∀ (c : ℂ) (D : ℕ), 2 * (fastImbalanceSize S : ℝ) * D ≤ ‖c‖ → L ≤ ‖c‖ →
        ∀ μ : MixedFastIndex S, additiveFastDegree μ ≤ D →
          ‖mixedDetuningSubstitution S (fastFiber S m) (fastBeta S) (c, 0, η) μ‖ *
            w ^ additiveFastDegree μ ≤ C := by
  classical
  set w₀ : ℝ≥0 := Real.toNNReal w with hw₀def
  have hw₀ : (w₀ : ℝ) = w := Real.coe_toNNReal w hw0
  have hw₀4 : 4 * (w₀ : ℝ) ≤ S.profileRadius := by rw [hw₀]; exact hw
  obtain ⟨L₁, hL₁⟩ := fastFiber_snorm_le_of_large_slope_uniform S h w₀ hw₀4
  obtain ⟨L0, hL0⟩ := fastFiber_differentiableOn_large_slope S h
  set E : ℝ := 2 * S.field.bound * 2 ^ (S.left.count + S.right.count) * (2 / S.stateRadius + 1)
    with hEdef
  set Θ : ℝ := 32 * S.field.bound * 2 ^ (S.left.count + S.right.count) *
    (2 / S.stateRadius + 1) / S.stateRadius with hΘdef
  have hE0 : 0 ≤ E := by
    rw [hEdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two S.field.bound_positive.le)
      (pow_nonneg zero_le_two _)) (add_nonneg (div_nonneg zero_le_two S.stateRadius_positive.le) zero_le_one)
  refine ⟨max (max L₁ L0) (max (max (16 * E) Θ) 1), fun m => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hL₁ m
  refine ⟨2 * max C₁ 0, mul_nonneg zero_le_two (le_max_right _ _), fun η hη c D hD hLc μ hμ => ?_⟩
  have hbd : ∀ x : ℝ, x ≤ max (max L₁ L0) (max (max (16 * E) Θ) 1) → x ≤ ‖c‖ := fun x hx => hx.trans hLc
  have hL₁c : L₁ ≤ ‖c‖ := hbd _ ((le_max_left L₁ L0).trans (le_max_left _ _))
  have hL0c : L0 ≤ ‖c‖ := hbd _ ((le_max_right L₁ L0).trans (le_max_left _ _))
  have hΘc : Θ ≤ ‖c‖ :=
    hbd _ (((le_max_right (16 * E) Θ).trans (le_max_left _ _)).trans (le_max_right _ _))
  have h1c : 1 ≤ ‖c‖ := hbd _ ((le_max_right (max (16 * E) Θ) 1).trans (le_max_right _ _))
  have h16c : 16 * E ≤ ‖c‖ :=
    hbd _ (((le_max_left (16 * E) Θ).trans (le_max_left _ _)).trans (le_max_right _ _))
  have hc0 : 0 < ‖c‖ := lt_of_lt_of_le one_pos h1c
  have hρpos : 0 < ‖c‖ / 8 := div_pos hc0 (by norm_num)
  have hρr : ‖c‖ / 8 < ‖c‖ / 4 := by linarith
  have hCnn : 0 ≤ max C₁ 0 := le_max_right _ _
  -- Taylor coefficients of the fibers along the slot `z`
  set Tay := taylorSeries (fun κ z => fastFiber S m κ (c, z, η)) with hTay
  have hcoeffTay : ∀ j : ℕ, PowerSeries.coeff j Tay =
      ser fun κ => iteratedDeriv j (fun z => fastFiber S m κ (c, z, η)) 0 / (j.factorial : ℂ) := by
    intro j
    simp [hTay, taylorSeries]
  -- Cauchy bound on each Taylor coefficient of the fiber family
  have hcauchy : ∀ j : ℕ, snorm (degLE Set.univ D) w₀
      (ser fun κ => iteratedDeriv j (fun z => fastFiber S m κ (c, z, η)) 0 / (j.factorial : ℂ)) ≤
      ENNReal.ofReal (max C₁ 0 / (‖c‖ / 8) ^ j) := by
    intro j
    refine fsub_snorm_le_of_finset _ w₀ _ (div_nonneg hCnn (pow_nonneg hρpos.le _)) fun F hF => ?_
    have hdiff : ∀ d ∈ F, DifferentiableOn ℂ (fun z => fastFiber S m (⇑d) (c, z, η))
        (Metric.ball 0 (‖c‖ / 4)) := fun d hd =>
      hL0 m (⇑d) c D η hη hD hL0c (hF d hd).2
    have hC : ∀ z : ℂ, ‖z‖ ≤ ‖c‖ / 8 → ∑ d ∈ F,
        (w₀ : ℝ) ^ additiveFastDegree (⇑d) * ‖fastFiber S m (⇑d) (c, z, η)‖ ≤ max C₁ 0 := by
      intro z hz
      have hzc : ‖z‖ ≤ ‖c‖ / 4 := by linarith [norm_nonneg c]
      have hsn := hC₁ η hη c z D hD hL₁c hzc
      have hfin := fsub_finset_le_of_snorm _ w₀ _ (le_max_right C₁ 0)
        (hsn.trans (ENNReal.ofReal_le_ofReal (le_max_left C₁ 0))) F hF
      simpa only [cf_ser] using hfin
    have hcs := fsub_taylor_weighted_le F (fun d z => fastFiber S m (⇑d) (c, z, η))
      (fun d => (w₀ : ℝ) ^ additiveFastDegree (⇑d)) (fun d => pow_nonneg (NNReal.coe_nonneg w₀) _)
      hρpos hρr (le_max_right C₁ 0) j hdiff hC
    have hfac : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    have hfac' : (j.factorial : ℝ) ≠ 0 := hfac.ne'
    calc ∑ d ∈ F, (w₀ : ℝ) ^ additiveFastDegree (⇑d) *
          ‖cf (ser fun κ => iteratedDeriv j (fun z => fastFiber S m κ (c, z, η)) 0 / (j.factorial : ℂ)) ⇑d‖
        = (∑ d ∈ F, (w₀ : ℝ) ^ additiveFastDegree (⇑d) *
            ‖iteratedDeriv j (fun z => fastFiber S m (⇑d) (c, z, η)) 0‖) / (j.factorial : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun d _ => ?_
          simp only [cf_ser, norm_div, Complex.norm_natCast]
          ring
      _ ≤ ((j.factorial : ℝ) * max C₁ 0 / (‖c‖ / 8) ^ j) / (j.factorial : ℝ) :=
          div_le_div_of_nonneg_right hcs hfac.le
      _ = max C₁ 0 / (‖c‖ / 8) ^ j := by field_simp
  -- The detuning has a weighted bound on the same index set
  have hbeta : snorm (degLE Set.univ D) w₀ (ser fun κ => fastBeta S κ (c, 0, η)) ≤ ENNReal.ofReal E := by
    have hpt : ∀ μ' ∈ degLE Set.univ D, ‖cf (ser fun κ => fastBeta S κ (c, 0, η)) μ'‖ ≤
        ((1 : ℝ≥0) : ℝ) * ‖cf (PowerSeries.coeff 0 (inputRhsSer S (c, 0, η))) μ'‖ := by
      intro μ' hμ'
      simpa [cf_ser] using fsub_beta_coeff_le S hc0 (η := η) hD hμ'.2
    have h1 := snorm_le_of_coeff_le (T := degLE Set.univ D) (w := w₀) (K := 1) hpt
    simp only [ENNReal.coe_one, one_mul] at h1
    have h2 := (inputSer_norm_le_of_large_slope S h hη hw₀4 hD hΘc).2.2
    exact h1.trans h2
  -- Composition with the balanced detuning, truncated at degree `D`
  have hφ0 : (fun κ => fastBeta S κ (c, 0, η)) 0 = 0 := by simp [fastBeta]
  have hφc : MvPowerSeries.constantCoeff (ser fun κ => fastBeta S κ (c, 0, η)) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hφ0
  set φs : FastSeries (S.left.count + S.right.count) := ser fun κ => fastBeta S κ (c, 0, η) with hφs
  have hsub : ∀ μ' : MixedFastIndex S,
      mixedDetuningSubstitution S (fastFiber S m) (fastBeta S) (c, 0, η) μ' = cf (vcomp Tay φs) μ' :=
    fun μ' => mixedStateComposition_eq_cf S (fun ν z => fastFiber S m ν (c, z, η)) hφ0 μ'
  have hcoef : ∀ μ' ∈ degLE Set.univ D, cf (vcomp Tay φs) μ' =
      cf (∑ j ∈ Finset.range (D + 1), PowerSeries.coeff j Tay * φs ^ j) μ' := by
    intro μ' hμ'
    have hdeg : additiveFastDegree (⇑(Finsupp.equivFunOnFinite.symm μ')) ≤ D := by
      simpa using hμ'.2
    unfold cf
    rw [coeff_vcomp_of_le hφc hdeg, map_sum]
  have hV : snorm (degLE Set.univ D) w₀ (vcomp Tay φs) ≤
      snorm (degLE Set.univ D) w₀ (∑ j ∈ Finset.range (D + 1), PowerSeries.coeff j Tay * φs ^ j) :=
    (snorm_congr hcoef).le
  have hT : IsLowerSet (degLE (Set.univ : Set (MixedFastIndex S)) D) := isLowerSet_degLE isLowerSet_univ D
  have hterm : ∀ j : ℕ, snorm (degLE Set.univ D) w₀ (PowerSeries.coeff j Tay * φs ^ j) ≤
      ENNReal.ofReal (max C₁ 0 / (‖c‖ / 8) ^ j * E ^ j) := by
    intro j
    have hpow := snorm_pow_le hT w₀ φs j
    calc snorm (degLE Set.univ D) w₀ (PowerSeries.coeff j Tay * φs ^ j)
        ≤ snorm (degLE Set.univ D) w₀ (PowerSeries.coeff j Tay) *
            snorm (degLE Set.univ D) w₀ (φs ^ j) := snorm_mul_le hT w₀ _ _
      _ ≤ snorm (degLE Set.univ D) w₀ (PowerSeries.coeff j Tay) * snorm (degLE Set.univ D) w₀ φs ^ j :=
          mul_le_mul' le_rfl hpow
      _ ≤ ENNReal.ofReal (max C₁ 0 / (‖c‖ / 8) ^ j) * ENNReal.ofReal E ^ j := by
          rw [hcoeffTay j]
          exact mul_le_mul' (hcauchy j) (pow_le_pow_left₀ (by positivity) hbeta j)
      _ = ENNReal.ofReal (max C₁ 0 / (‖c‖ / 8) ^ j * E ^ j) := by
          rw [ENNReal.ofReal_mul (div_nonneg hCnn (pow_nonneg hρpos.le _)), ENNReal.ofReal_pow hE0]
  -- The geometric sum: each term carries a factor `(E / (‖c‖/8))^j ≤ 2^{-j}`
  have hsum_bound : ∑ j ∈ Finset.range (D + 1), max C₁ 0 / (‖c‖ / 8) ^ j * E ^ j ≤ 2 * max C₁ 0 := by
    have hq0 : 0 ≤ E / (‖c‖ / 8) := div_nonneg hE0 hρpos.le
    have hq : E / (‖c‖ / 8) ≤ 1 / 2 := by
      rw [div_le_iff₀ hρpos]
      linarith
    calc ∑ j ∈ Finset.range (D + 1), max C₁ 0 / (‖c‖ / 8) ^ j * E ^ j
        = max C₁ 0 * ∑ j ∈ Finset.range (D + 1), (E / (‖c‖ / 8)) ^ j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [div_pow E (‖c‖ / 8) j, div_mul_eq_mul_div, mul_div_assoc]
      _ ≤ max C₁ 0 * ∑ j ∈ Finset.range (D + 1), (1 / 2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ hq0 hq j) hCnn
      _ ≤ max C₁ 0 * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hCnn
      _ = 2 * max C₁ 0 := by ring
  have hVp_bound : snorm (degLE Set.univ D) w₀
      (∑ j ∈ Finset.range (D + 1), PowerSeries.coeff j Tay * φs ^ j) ≤ ENNReal.ofReal (2 * max C₁ 0) := by
    refine (fsub_snorm_sum_le _ w₀ _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · exact ENNReal.ofReal_le_ofReal hsum_bound
    · intro j _
      exact mul_nonneg (div_nonneg hCnn (pow_nonneg hρpos.le _)) (pow_nonneg hE0 _)
  -- Conclude at the given index `μ`
  have hfin : snorm (degLE Set.univ D) w₀ (vcomp Tay φs) ≤ ENNReal.ofReal (2 * max C₁ 0) :=
    hV.trans hVp_bound
  have hμT : μ ∈ degLE Set.univ D := ⟨Set.mem_univ _, hμ⟩
  have hle := (coeff_le_snorm (degLE Set.univ D) w₀ (vcomp Tay φs) hμT).trans hfin
  have hn' : ENNReal.ofReal ‖cf (vcomp Tay φs) μ‖ = (‖cf (vcomp Tay φs) μ‖₊ : ℝ≥0∞) := by
    rw [← coe_nnnorm, ENNReal.ofReal_coe_nnreal]
  have hconv : (‖cf (vcomp Tay φs) μ‖₊ : ℝ≥0∞) * (w₀ : ℝ≥0∞) ^ additiveFastDegree μ =
      ENNReal.ofReal (‖cf (vcomp Tay φs) μ‖ * (w₀ : ℝ) ^ additiveFastDegree μ) := by
    rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_pow (NNReal.coe_nonneg w₀),
      ENNReal.ofReal_coe_nnreal, hn', mul_comm]
  rw [hconv] at hle
  rw [hsub μ, ← hw₀]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two (le_max_right _ _))).mp hle

end Hilbert16.MixedLayers
