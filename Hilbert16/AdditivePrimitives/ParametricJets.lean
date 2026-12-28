import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditivePrimitives.Holomorphy
import Hilbert16.AdditivePrimitives.JetCauchy
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
/-!
# Jets of parametric integrals

Let `G s z` be jointly continuous for `s ∈ [a,b]` and `z` in an open set of
`ℂ^m`, and analytic in `z`. Then `z ↦ ∫ s in a..b, G s z` is analytic, its
jets are the integrals of the jets of `G`, and `(t, z) ↦ ∫ s in t..b, G s z`
is jointly continuous. Uniform jet bounds come from Cauchy estimates on a
polydisc where `G` is uniformly bounded, and measurability of the jets in `s`
from difference quotients.
-/

noncomputable section

namespace Hilbert16.AdditivePrimitives

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology BigOperators Interval

variable {m : ℕ}

/-- Joint continuity and analyticity in the complex variables. -/
structure ParamAnalytic (U : Set (ComplexSpace m)) (G : ℝ → ComplexSpace m → ℂ) (a b : ℝ) :
    Prop where
  analytic : ∀ s ∈ Icc a b, AnalyticOnNhd ℂ (G s) U
  continuous : ContinuousOn (fun p : ℝ × ComplexSpace m => G p.1 p.2) (Icc a b ×ˢ U)

variable {U : Set (ComplexSpace m)} {G : ℝ → ComplexSpace m → ℂ} {a b : ℝ}

theorem ParamAnalytic.continuousOn_slice (hG : ParamAnalytic U G a b) {z : ComplexSpace m}
    (hz : z ∈ U) : ContinuousOn (fun s => G s z) (Icc a b) :=
  hG.continuous.comp (continuousOn_id.prodMk continuousOn_const) fun _ hs => Set.mk_mem_prod hs hz

theorem ParamAnalytic.local_bound (hG : ParamAnalytic U G a b) (hU : IsOpen U)
    {z₀ : ComplexSpace m} (hz₀ : z₀ ∈ U) :
    ∃ δ > 0, Metric.closedBall z₀ δ ⊆ U ∧
      ∃ M, ∀ s ∈ Icc a b, ∀ y ∈ Metric.closedBall z₀ δ, ‖G s y‖ ≤ M := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  refine ⟨ε / 2, half_pos hε, (Metric.closedBall_subset_ball (by linarith)).trans hball, ?_⟩
  have hK : IsCompact (Icc a b ×ˢ Metric.closedBall z₀ (ε / 2)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hsub : Icc a b ×ˢ Metric.closedBall z₀ (ε / 2) ⊆ Icc a b ×ˢ U :=
    prod_mono le_rfl ((Metric.closedBall_subset_ball (by linarith)).trans hball)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hG.continuous.mono hsub)
  exact ⟨M, fun s hs y hy => hM (s, y) ⟨hs, hy⟩⟩

theorem ParamAnalytic.jet_bound (hG : ParamAnalytic U G a b) {z₀ : ComplexSpace m} {δ M : ℝ}
    (hδ : 0 < δ) (hball : Metric.closedBall z₀ δ ⊆ U)
    (hM : ∀ s ∈ Icc a b, ∀ y ∈ Metric.closedBall z₀ δ, ‖G s y‖ ≤ M) (word : List (Fin m))
    {s : ℝ} (hs : s ∈ Icc a b) {y : ComplexSpace m} (hy : y ∈ Metric.closedBall z₀ (δ / 2)) :
    ‖Elimination.complexProfileJet word (G s) y‖ ≤ M * ((word.length : ℝ) / (δ / 2)) ^ word.length := by
  have hsub : Metric.closedBall y (δ / 2) ⊆ Metric.closedBall z₀ δ := by
    intro x hx
    rw [Metric.mem_closedBall] at hx hy ⊢
    calc dist x z₀ ≤ dist x y + dist y z₀ := dist_triangle _ _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add hx hy
      _ = δ := by ring
  exact norm_complexProfileJet_le (hG.analytic s hs) (half_pos hδ) (hsub.trans hball)
    (fun x hx => hM s hs x (hsub hx)) word

/-- Jets of `G s` at a fixed point are measurable in `s`. -/
theorem ParamAnalytic.aestronglyMeasurable_jet (hG : ParamAnalytic U G a b) (hU : IsOpen U)
    (hab : a ≤ b) : ∀ (word : List (Fin m)) {y : ComplexSpace m}, y ∈ U →
      AEStronglyMeasurable (fun s => Elimination.complexProfileJet word (G s) y)
        (volume.restrict (Ι a b))
  | [], y, hy => by
    rw [uIoc_of_le hab]
    have hc : ContinuousOn (fun s => G s y) (Icc a b) :=
      hG.continuous.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, hy⟩
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  | i :: word, y, hy => by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y hy
    set t : ℕ → ℂ := fun n => ((r / (n + 2) : ℝ) : ℂ) with ht
    have ht0 : ∀ n, t n ≠ 0 := by
      intro n; simp only [ht, ne_eq, Complex.ofReal_eq_zero]; positivity
    have htn : ∀ n, ‖t n‖ < r := by
      intro n
      simp only [ht, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
      nlinarith
    have hmem : ∀ n, y + t n • Pi.single i (1 : ℂ) ∈ U := by
      intro n
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      calc ‖t n‖ * ‖(Pi.single i (1 : ℂ) : ComplexSpace m)‖ ≤ ‖t n‖ * 1 := by
            gcongr
            exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
              by_cases h : j = i
              · subst h; simp
              · simp [h]
        _ < r := by rw [mul_one]; exact htn n
    have htt : Tendsto t atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall ht0⟩
      have : Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
          tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        exact h2.const_div_atTop r
      have := (Complex.continuous_ofReal.tendsto 0).comp this
      simpa [ht, Function.comp_def] using this
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun n s => (t n)⁻¹ • (Elimination.complexProfileJet word (G s)
        (y + t n • Pi.single i 1) - Elimination.complexProfileJet word (G s) y))
      (fun n => ?_) ?_
    · exact ((ParamAnalytic.aestronglyMeasurable_jet hG hU hab word (hmem n)).sub
        (ParamAnalytic.aestronglyMeasurable_jet hG hU hab word hy)).const_smul (t n)⁻¹
    · rw [uIoc_of_le hab]
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
      have hs' : s ∈ Icc a b := Ioc_subset_Icc_self hs
      have hd : DifferentiableAt ℂ (Elimination.complexProfileJet word (G s)) y :=
        (analyticOnNhd_jet (hG.analytic s hs') word y hy).differentiableAt
      have hline : HasDerivAt (fun τ : ℂ => Elimination.complexProfileJet word (G s)
          (y + τ • Pi.single i 1))
          (fderiv ℂ (Elimination.complexProfileJet word (G s)) y (Pi.single i 1)) 0 := by
        have h1 : HasDerivAt (fun τ : ℂ => y + τ • (Pi.single i (1 : ℂ) : ComplexSpace m))
            (Pi.single i 1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const
            (Pi.single i (1 : ℂ) : ComplexSpace m)).const_add y
        have h2 : HasFDerivAt (Elimination.complexProfileJet word (G s))
            (fderiv ℂ (Elimination.complexProfileJet word (G s)) y)
            (y + (0 : ℂ) • (Pi.single i (1 : ℂ) : ComplexSpace m)) := by
          simpa using hd.hasFDerivAt
        exact h2.comp_hasDerivAt (0 : ℂ) h1
      have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hline).comp htt
      simpa [Function.comp_def, complexProfileJet_cons, coordDeriv] using hslope

/-- A continuous linear functional on `ℂ^m` is the sum of its coordinate values. -/
theorem clm_eq_sum_proj (L : ComplexSpace m →L[ℂ] ℂ) :
    L = ∑ i, L (Pi.single i 1) • ContinuousLinearMap.proj i := by
  ext1 v
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (v i) : ComplexSpace m) = v i • Pi.single i 1 := by
    funext j; by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [this, map_smul, smul_eq_mul, mul_comm]

theorem norm_clm_le_sum (L : ComplexSpace m →L[ℂ] ℂ) : ‖L‖ ≤ ∑ i, ‖L (Pi.single i 1)‖ := by
  conv_lhs => rw [clm_eq_sum_proj L]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  calc ‖L (Pi.single i 1)‖ * ‖(ContinuousLinearMap.proj i : ComplexSpace m →L[ℂ] ℂ)‖
      ≤ ‖L (Pi.single i 1)‖ * 1 := by
        gcongr
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
          rw [one_mul]; exact norm_le_pi_norm v i
    _ = _ := mul_one _

/-- Differentiation of the parametric integral of a jet. -/
theorem ParamAnalytic.hasFDerivAt_integral_jet (hG : ParamAnalytic U G a b) (hU : IsOpen U)
    (hab : a ≤ b) (word : List (Fin m)) {z₀ : ComplexSpace m} (hz₀ : z₀ ∈ U) :
    HasFDerivAt (fun z => ∫ s in a..b, Elimination.complexProfileJet word (G s) z)
      (∫ s in a..b, fderiv ℂ (Elimination.complexProfileJet word (G s)) z₀) z₀ ∧
    IntervalIntegrable (fun s => fderiv ℂ (Elimination.complexProfileJet word (G s)) z₀)
      volume a b := by
  obtain ⟨δ, hδ, hball, M, hM⟩ := hG.local_bound hU hz₀
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, hab⟩ z₀ (Metric.mem_closedBall_self hδ.le))
  set n := word.length
  set B : ℝ := (m : ℝ) * (M * (((n + 1 : ℕ) : ℝ) / (δ / 2)) ^ (n + 1)) with hB
  have hU2 : Metric.closedBall z₀ (δ / 2) ⊆ U :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hball
  have hfd_bound : ∀ s ∈ Icc a b, ∀ x ∈ Metric.closedBall z₀ (δ / 2),
      ‖fderiv ℂ (Elimination.complexProfileJet word (G s)) x‖ ≤ B := by
    intro s hs x hx
    refine (norm_clm_le_sum _).trans ?_
    calc ∑ i, ‖fderiv ℂ (Elimination.complexProfileJet word (G s)) x (Pi.single i 1)‖
        ≤ ∑ _i : Fin m, M * (((n + 1 : ℕ) : ℝ) / (δ / 2)) ^ (n + 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := hG.jet_bound hδ hball hM (i :: word) hs hx
          simpa [complexProfileJet_cons, coordDeriv, n] using this
      _ = B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmeas_fd : AEStronglyMeasurable
      (fun s => fderiv ℂ (Elimination.complexProfileJet word (G s)) z₀) (volume.restrict (Ι a b)) := by
    have hsum : AEStronglyMeasurable (fun s => ∑ i, Elimination.complexProfileJet (i :: word) (G s) z₀ •
        (ContinuousLinearMap.proj i : ComplexSpace m →L[ℂ] ℂ)) (volume.restrict (Ι a b)) := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
      exact (hG.aestronglyMeasurable_jet hU hab (i :: word) hz₀).smul_const _
    refine hsum.congr (Eventually.of_forall fun s => ?_)
    simp only
    rw [clm_eq_sum_proj (fderiv ℂ (Elimination.complexProfileJet word (G s)) z₀)]
    simp [complexProfileJet_cons, coordDeriv]
  have hint_fd : IntervalIntegrable (fun s => fderiv ℂ (Elimination.complexProfileJet word (G s)) z₀)
      volume a b := by
    rw [intervalIntegrable_iff]
    refine Integrable.mono' (g := fun _ => B) ?_ hmeas_fd ?_
    · rw [uIoc_of_le hab]
      exact (continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [uIoc_of_le hab]
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
      hfd_bound s (Ioc_subset_Icc_self hs) z₀ (Metric.mem_closedBall_self (by linarith))
  refine ⟨?_, hint_fd⟩
  have hjet_bound : ∀ s ∈ Icc a b, ‖Elimination.complexProfileJet word (G s) z₀‖ ≤
      M * ((n : ℝ) / (δ / 2)) ^ n :=
    fun s hs => hG.jet_bound hδ hball hM word hs (Metric.mem_closedBall_self (by linarith))
  have hint : IntervalIntegrable (fun s => Elimination.complexProfileJet word (G s) z₀) volume a b := by
    rw [intervalIntegrable_iff]
    refine Integrable.mono' (g := fun _ => M * ((n : ℝ) / (δ / 2)) ^ n) ?_
      (hG.aestronglyMeasurable_jet hU hab word hz₀) ?_
    · rw [uIoc_of_le hab]
      exact (continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [uIoc_of_le hab]
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
      hjet_bound s (Ioc_subset_Icc_self hs)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z s => Elimination.complexProfileJet word (G s) z)
    (F' := fun z s => fderiv ℂ (Elimination.complexProfileJet word (G s)) z)
    (s := Metric.ball z₀ (δ / 2)) (bound := fun _ => B)
    (Metric.ball_mem_nhds z₀ (half_pos hδ)) ?_ hint hmeas_fd ?_ intervalIntegrable_const ?_
  · filter_upwards [hU.mem_nhds hz₀] with x hx
    exact hG.aestronglyMeasurable_jet hU hab word hx
  · rw [uIoc_of_le hab]
    refine Eventually.of_forall fun s hs x hx => ?_
    exact hfd_bound s (Ioc_subset_Icc_self hs) x (Metric.ball_subset_closedBall hx)
  · rw [uIoc_of_le hab]
    refine Eventually.of_forall fun s hs x hx => ?_
    have hxU : x ∈ U := hU2 (Metric.ball_subset_closedBall hx)
    exact (analyticOnNhd_jet (hG.analytic s (Ioc_subset_Icc_self hs)) word x hxU).differentiableAt.hasFDerivAt

/-- Coordinate derivatives of parametric integrals of jets. -/
theorem ParamAnalytic.coordDeriv_integral_jet (hG : ParamAnalytic U G a b) (hU : IsOpen U)
    (hab : a ≤ b) (word : List (Fin m)) {z₀ : ComplexSpace m} (hz₀ : z₀ ∈ U) (i : Fin m) :
    coordDeriv i (fun z => ∫ s in a..b, Elimination.complexProfileJet word (G s) z) z₀ =
      ∫ s in a..b, Elimination.complexProfileJet (i :: word) (G s) z₀ := by
  obtain ⟨h, hint⟩ := hG.hasFDerivAt_integral_jet hU hab word hz₀
  rw [coordDeriv, h.fderiv, ContinuousLinearMap.intervalIntegral_apply hint]
  rfl

/-- Jets of parametric integrals are integrals of jets. -/
theorem ParamAnalytic.jet_integral (hG : ParamAnalytic U G a b) (hU : IsOpen U) (hab : a ≤ b) :
    ∀ (word : List (Fin m)) {z : ComplexSpace m}, z ∈ U →
      Elimination.complexProfileJet word (fun y => ∫ s in a..b, G s y) z =
        ∫ s in a..b, Elimination.complexProfileJet word (G s) z
  | [], _, _ => rfl
  | i :: word, z, hz => by
    rw [complexProfileJet_cons, coordDeriv]
    have heq : Elimination.complexProfileJet word (fun y => ∫ s in a..b, G s y) =ᶠ[𝓝 z]
        fun y => ∫ s in a..b, Elimination.complexProfileJet word (G s) y := by
      filter_upwards [hU.mem_nhds hz] with y hy using ParamAnalytic.jet_integral hG hU hab word hy
    rw [heq.fderiv_eq, ← coordDeriv]
    exact hG.coordDeriv_integral_jet hU hab word hz i

theorem ParamAnalytic.differentiableOn_integral (hG : ParamAnalytic U G a b) (hU : IsOpen U)
    (hab : a ≤ b) : DifferentiableOn ℂ (fun z => ∫ s in a..b, G s z) U := fun z hz =>
  (hG.hasFDerivAt_integral_jet hU hab [] hz).1.differentiableAt.differentiableWithinAt

theorem ParamAnalytic.analyticOnNhd_integral (hG : ParamAnalytic U G a b) (hU : IsOpen U)
    (hab : a ≤ b) : AnalyticOnNhd ℂ (fun z => ∫ s in a..b, G s z) U :=
  analyticOnNhd_of_differentiableOn_complexSpace hU (hG.differentiableOn_integral hU hab)

theorem ParamAnalytic.mono (hG : ParamAnalytic U G a b) {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    ParamAnalytic U G a' b' :=
  ⟨fun s hs => hG.analytic s ⟨ha.trans hs.1, hs.2.trans hb⟩,
    hG.continuous.mono (prod_mono (Icc_subset_Icc ha hb) le_rfl)⟩

/-- Joint continuity of the inward primitive. -/
theorem ParamAnalytic.continuousOn_primitive (hG : ParamAnalytic U G a b) (hab : a ≤ b) :
    ContinuousOn (fun p : ℝ × ComplexSpace m => ∫ s in p.1..b, G s p.2) (Icc a b ×ˢ U) := by
  set f : U → ℝ → ℂ := fun x t => G (projIcc a b hab t) x with hf
  have hfc : Continuous (Function.uncurry f) := by
    have h1 : Continuous fun p : U × ℝ => ((projIcc a b hab p.2 : ℝ), (p.1 : ComplexSpace m)) :=
      (continuous_subtype_val.comp ((continuous_projIcc).comp continuous_snd)).prodMk
        (continuous_subtype_val.comp continuous_fst)
    refine hG.continuous.comp_continuous h1 fun p => ⟨(projIcc a b hab p.2).2, p.1.2⟩
  have hprim := intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := volume) (a₀ := b) hfc
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Icc a b ×ˢ U).domRestrict (fun p : ℝ × ComplexSpace m => ∫ s in p.1..b, G s p.2) =
      fun p => -((fun q : U × ℝ => ∫ t in b..q.2, f q.1 t) (⟨p.1.2, p.2.2⟩, p.1.1)) := by
    funext p
    simp only [Set.domRestrict_apply]
    rw [intervalIntegral.integral_symm]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    have hp := p.2
    have ht' : t ∈ Icc a b := by
      rw [uIcc_comm, uIcc_of_le hp.1.2] at ht
      exact ⟨hp.1.1.trans ht.1, ht.2⟩
    simp only [hf, projIcc_of_mem hab ht']
  rw [heq]
  refine (hprim.comp ?_).neg
  exact Continuous.prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => p.2.2)
    (continuous_fst.comp continuous_subtype_val)

end Hilbert16.AdditivePrimitives
