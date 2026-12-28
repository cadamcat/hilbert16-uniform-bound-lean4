import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral
import Hilbert16.AdditivePrimitives.Holomorphy
import Hilbert16.AdditivePrimitives.JetCauchy
import Hilbert16.AdditivePrimitives.ParametricContinuity
import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
/-!
# Parametric integrals to infinity

Let `g s z` be jointly continuous for `s ≥ a` and `z` in an open set of
`ℂ^m`, analytic in `z`, and locally dominated by an integrable function of
`s`. Then the integrals `∫ s in Ioi w, g s z` are analytic in `z`, jointly
continuous in `(w, z)` and differentiable in `w` with derivative `-g w z`.
-/

noncomputable section

namespace Hilbert16.AdditivePrimitives

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology BigOperators Interval

variable {m : ℕ}

/-- Hypotheses for parametric integrals to infinity. -/
structure ImproperData (U : Set (ComplexSpace m)) (g : ℝ → ComplexSpace m → ℂ) (a : ℝ) : Prop where
  open_set : IsOpen U
  continuous : ContinuousOn (fun p : ℝ × ComplexSpace m => g p.1 p.2) (Ici a ×ˢ U)
  analytic : ∀ s ∈ Ici a, AnalyticOnNhd ℂ (g s) U
  dominated : ∀ y₀ ∈ U, ∃ δ > 0, Metric.closedBall y₀ δ ⊆ U ∧ ∃ φ : ℝ → ℝ,
    IntegrableOn φ (Ioi a) ∧ ∀ s ∈ Ioi a, ∀ y ∈ Metric.closedBall y₀ δ, ‖g s y‖ ≤ φ s

variable {U : Set (ComplexSpace m)} {g : ℝ → ComplexSpace m → ℂ} {a : ℝ}

theorem ImproperData.aestronglyMeasurable (h : ImproperData U g a) {y : ComplexSpace m}
    (hy : y ∈ U) {w : ℝ} (hw : a ≤ w) :
    AEStronglyMeasurable (fun s => g s y) (volume.restrict (Ioi w)) := by
  have hc : ContinuousOn (fun s => g s y) (Ici a) :=
    h.continuous.comp (continuousOn_id.prodMk continuousOn_const) fun _ hs => Set.mk_mem_prod hs hy
  exact (hc.mono (fun s hs => le_of_lt (lt_of_le_of_lt hw hs))).aestronglyMeasurable measurableSet_Ioi

theorem ImproperData.integrableOn (h : ImproperData U g a) {y : ComplexSpace m} (hy : y ∈ U)
    {w : ℝ} (hw : a ≤ w) : IntegrableOn (fun s => g s y) (Ioi w) := by
  obtain ⟨δ, hδ, _, φ, hφ, hb⟩ := h.dominated y hy
  refine Integrable.mono' (hφ.mono_set (Ioi_subset_Ioi hw)) (h.aestronglyMeasurable hy hw) ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
    hb s (lt_of_le_of_lt hw hs) y (Metric.mem_closedBall_self hδ.le)

/-- Analyticity of parametric integrals to infinity. -/
theorem ImproperData.analyticOnNhd (h : ImproperData U g a) {w : ℝ} (hw : a ≤ w) :
    AnalyticOnNhd ℂ (fun y => ∫ s in Ioi w, g s y) U := by
  refine analyticOnNhd_of_differentiableOn_complexSpace h.open_set fun y₀ hy₀ => ?_
  obtain ⟨δ, hδ, hball, φ, hφ, hb⟩ := h.dominated y₀ hy₀
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hsub : ∀ y ∈ Metric.ball y₀ (δ / 2), Metric.closedBall y (δ / 2) ⊆ Metric.closedBall y₀ δ := by
    intro y hy x hx
    rw [Metric.mem_ball] at hy; rw [Metric.mem_closedBall] at hx ⊢
    calc dist x y₀ ≤ dist x y + dist y y₀ := dist_triangle _ _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add hx hy.le
      _ = δ := by ring
  have hU2 : Metric.ball y₀ (δ / 2) ⊆ U := fun y hy =>
    hball (hsub y hy (Metric.mem_closedBall_self hδ2.le))
  -- coordinate derivative bounds from Cauchy estimates
  have hcd : ∀ s ∈ Ioi a, ∀ y ∈ Metric.ball y₀ (δ / 2), ∀ i : Fin m,
      ‖coordDeriv i (g s) y‖ ≤ φ s * (1 / (δ / 2)) := by
    intro s hs y hy i
    have hj := norm_complexProfileJet_le (h.analytic s (mem_Ici.mpr (le_of_lt hs))) hδ2
      ((hsub y hy).trans hball) (fun x hx => hb s hs x (hsub y hy hx)) [i]
    simpa [complexProfileJet_cons, complexProfileJet, coordDeriv] using hj
  have hfd : ∀ s ∈ Ioi a, ∀ y ∈ Metric.ball y₀ (δ / 2),
      ‖fderiv ℂ (g s) y‖ ≤ m * (φ s * (1 / (δ / 2))) := by
    intro s hs y hy
    refine (norm_clm_le_sum _).trans ?_
    calc ∑ i, ‖fderiv ℂ (g s) y (Pi.single i 1)‖ ≤ ∑ _i : Fin m, φ s * (1 / (δ / 2)) :=
          Finset.sum_le_sum fun i _ => hcd s hs y hy i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmeas_fd : AEStronglyMeasurable (fun s => fderiv ℂ (g s) y₀) (volume.restrict (Ioi w)) := by
    -- the coordinate derivatives are limits of difference quotients
    have hcoord : ∀ i : Fin m, AEStronglyMeasurable (fun s => coordDeriv i (g s) y₀)
        (volume.restrict (Ioi w)) := by
      intro i
      set t : ℕ → ℂ := fun n => ((δ / 4 / (n + 2) : ℝ) : ℂ) with ht
      have ht0 : ∀ n, t n ≠ 0 := by
        intro n; simp only [ht, ne_eq, Complex.ofReal_eq_zero]; positivity
      have hmem : ∀ n, y₀ + t n • Pi.single i (1 : ℂ) ∈ U := by
        intro n
        apply hU2
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
        have h1 : ‖t n‖ < δ / 2 := by
          simp only [ht, Complex.norm_real, Real.norm_eq_abs]
          rw [abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
          nlinarith
        calc ‖t n‖ * ‖(Pi.single i (1 : ℂ) : ComplexSpace m)‖ ≤ ‖t n‖ * 1 :=
              mul_le_mul_of_nonneg_left (norm_single_one i) (norm_nonneg _)
          _ < δ / 2 := by rw [mul_one]; exact h1
      have htt : Tendsto t atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall ht0⟩
        have : Tendsto (fun n : ℕ => δ / 4 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
            tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
          exact h2.const_div_atTop _
        have := (Complex.continuous_ofReal.tendsto 0).comp this
        simpa [ht, Function.comp_def] using this
      refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
        (f := fun n s => (t n)⁻¹ • (g s (y₀ + t n • Pi.single i 1) - g s y₀)) (fun n => ?_) ?_
      · exact ((h.aestronglyMeasurable (hmem n) hw).sub (h.aestronglyMeasurable hy₀ hw)).const_smul
          (t n)⁻¹
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_
        have hs' : s ∈ Ici a := le_of_lt (lt_of_le_of_lt hw hs)
        have hd : DifferentiableAt ℂ (g s) y₀ := (h.analytic s hs' y₀ hy₀).differentiableAt
        have hline : HasDerivAt (fun τ : ℂ => g s (y₀ + τ • Pi.single i 1))
            (fderiv ℂ (g s) y₀ (Pi.single i 1)) 0 := by
          have h1 : HasDerivAt (fun τ : ℂ => y₀ + τ • (Pi.single i (1 : ℂ) : ComplexSpace m))
              (Pi.single i 1) 0 :=
            (((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single i (1 : ℂ) : ComplexSpace m)).const_add
              y₀).congr_deriv (one_smul _ _)
          have h2 : HasFDerivAt (g s) (fderiv ℂ (g s) y₀)
              (y₀ + (0 : ℂ) • (Pi.single i (1 : ℂ) : ComplexSpace m)) := by
            simpa using hd.hasFDerivAt
          exact h2.comp_hasDerivAt (0 : ℂ) h1
        have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hline).comp htt
        simpa [Function.comp_def, coordDeriv] using hslope
    have hsum : AEStronglyMeasurable (fun s => ∑ i, coordDeriv i (g s) y₀ •
        (ContinuousLinearMap.proj i : ComplexSpace m →L[ℂ] ℂ)) (volume.restrict (Ioi w)) :=
      Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hcoord i).smul_const _
    refine hsum.congr (Eventually.of_forall fun s => ?_)
    simp only
    rw [clm_eq_sum_proj (fderiv ℂ (g s) y₀)]
    simp [coordDeriv]
  have hbound_int : Integrable (fun s => (m : ℝ) * (φ s * (1 / (δ / 2)))) (volume.restrict (Ioi w)) :=
    ((hφ.mono_set (Ioi_subset_Ioi hw)).mul_const _).const_mul _
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict (Ioi w))
    (F := fun y s => g s y) (F' := fun y s => fderiv ℂ (g s) y)
    (bound := fun s => (m : ℝ) * (φ s * (1 / (δ / 2)))) (Metric.ball_mem_nhds y₀ hδ2)
    (by
      filter_upwards [h.open_set.mem_nhds hy₀] with y hy
      exact h.aestronglyMeasurable hy hw)
    (h.integrableOn hy₀ hw) hmeas_fd
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs y hy =>
      hfd s (lt_of_le_of_lt hw hs) y hy)
    hbound_int
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs y hy =>
      ((h.analytic s (le_of_lt (lt_of_le_of_lt hw hs)) y (hU2 hy)).differentiableAt).hasFDerivAt)
  exact hd.differentiableAt.differentiableWithinAt

theorem ImproperData.split (h : ImproperData U g a) {y : ComplexSpace m} (hy : y ∈ U)
    {t : ℝ} (ht : a ≤ t) :
    ∫ s in Ioi t, g s y = (∫ s in Ioi a, g s y) - ∫ s in a..t, g s y := by
  have hc : ContinuousOn (fun s => g s y) (Ici a) :=
    h.continuous.comp (continuousOn_id.prodMk continuousOn_const) fun _ hs => Set.mk_mem_prod hs hy
  have h1 : IntegrableOn (fun s => g s y) (Ioc a t) :=
    (h.integrableOn hy le_rfl).mono_set Ioc_subset_Ioi_self
  have h2 : IntegrableOn (fun s => g s y) (Ioi t) := h.integrableOn hy ht
  rw [← Ioc_union_Ioi_eq_Ioi ht, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2,
    intervalIntegral.integral_of_le ht]
  ring

theorem ImproperData.mono_param (h : ImproperData U g a) {b : ℝ} (hab : a ≤ b) :
    ParamAnalytic U g a b :=
  ⟨fun s hs => h.analytic s hs.1, h.continuous.mono (prod_mono Icc_subset_Ici_self le_rfl)⟩

/-- Differentiation in the lower limit. -/
theorem ImproperData.hasDerivAt (h : ImproperData U g a) {y : ComplexSpace m} (hy : y ∈ U)
    {w : ℝ} (hw : a < w) :
    HasDerivAt (fun t => ∫ s in Ioi t, g s y) (-g w y) w := by
  have hc : ContinuousOn (fun s => g s y) (Ici a) :=
    h.continuous.comp (continuousOn_id.prodMk continuousOn_const) fun _ hs => Set.mk_mem_prod hs hy
  have heq : (fun t => (∫ s in Ioi a, g s y) - ∫ s in a..t, g s y) =ᶠ[𝓝 w]
      fun t => ∫ s in Ioi t, g s y := by
    filter_upwards [Ioi_mem_nhds hw] with t ht
    exact (h.split hy ht.le).symm
  have hint : IntervalIntegrable (fun s => g s y) volume a w :=
    (hc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hw.le
  have hmeas : StronglyMeasurableAtFilter (fun s => g s y) (𝓝 w) :=
    (hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi w hw
  have hca : ContinuousAt (fun s => g s y) w := hc.continuousAt (Ici_mem_nhds hw)
  have hd := (intervalIntegral.integral_hasDerivAt_right hint hmeas hca).const_sub
    (∫ s in Ioi a, g s y)
  exact hd.congr_of_eventuallyEq heq.symm

/-- Joint continuity of parametric integrals to infinity. -/
theorem ImproperData.continuousOn (h : ImproperData U g a) :
    ContinuousOn (fun p : ℝ × ComplexSpace m => ∫ s in Ioi p.1, g s p.2) (Ici a ×ˢ U) := by
  intro p hp
  obtain ⟨hpa, hpy⟩ := hp
  -- the integral from `a`
  have h1 : ContinuousWithinAt (fun p : ℝ × ComplexSpace m => ∫ s in Ioi a, g s p.2)
      (Ici a ×ˢ U) p := by
    obtain ⟨δ, hδ, hball, φ, hφ, hb⟩ := h.dominated p.2 hpy
    have hnb : ∀ᶠ x in 𝓝[Ici a ×ˢ U] p, x.2 ∈ Metric.closedBall p.2 δ := by
      have : Metric.closedBall p.2 δ ∈ 𝓝 p.2 := Metric.closedBall_mem_nhds _ hδ
      exact nhdsWithin_le_nhds ((continuous_snd.tendsto p).eventually this)
    refine continuousWithinAt_of_dominated (μ := volume.restrict (Ioi a))
      (F := fun (x : ℝ × ComplexSpace m) s => g s x.2) (bound := φ) ?_ ?_ hφ ?_
    · filter_upwards [hnb] with x hx
      exact h.aestronglyMeasurable (hball hx) le_rfl
    · filter_upwards [hnb] with x hx
      exact ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
        hb s hs (x : ℝ × ComplexSpace m).2 hx
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_
      have hc : ContinuousOn (fun y => g s y) U :=
        h.continuous.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy =>
          Set.mk_mem_prod (mem_Ici.mpr (le_of_lt hs)) hy
      exact ((hc.continuousAt (h.open_set.mem_nhds hpy)).comp continuous_snd.continuousAt).continuousWithinAt
  -- the integral from `a` to `t`
  have h2 : ContinuousWithinAt (fun p : ℝ × ComplexSpace m => ∫ s in a..p.1, g s p.2)
      (Ici a ×ˢ U) p := by
    set b := p.1 + 1
    have hpa' : a ≤ p.1 := hpa
    have hab : a ≤ b := by linarith
    have hP := h.mono_param hab
    have hprim := hP.continuousOn_primitive hab
    have hfull : ContinuousOn (fun p : ℝ × ComplexSpace m => ∫ s in a..b, g s p.2) (Icc a b ×ˢ U) := by
      have := hprim.comp (continuousOn_const.prodMk continuousOn_snd)
        fun (x : ℝ × ComplexSpace m) (hx : x ∈ Icc a b ×ˢ U) => Set.mk_mem_prod ⟨le_rfl, hab⟩ hx.2
      simpa [Function.comp_def] using this
    have hcomb : ContinuousOn (fun p : ℝ × ComplexSpace m => (∫ s in a..b, g s p.2) -
        ∫ s in p.1..b, g s p.2) (Icc a b ×ˢ U) := hfull.sub hprim
    have heq : ∀ x ∈ Icc a b ×ˢ U, (∫ s in a..x.1, g s x.2) =
        (∫ s in a..b, g s x.2) - ∫ s in x.1..b, g s x.2 := by
      intro x hx
      have hc : ContinuousOn (fun s => g s x.2) (Icc a b) := hP.continuousOn_slice hx.2
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := x.1)
        ((hc.mono (Icc_subset_Icc le_rfl hx.1.2)).intervalIntegrable_of_Icc hx.1.1)
        ((hc.mono (Icc_subset_Icc hx.1.1 le_rfl)).intervalIntegrable_of_Icc hx.1.2)]
      ring
    have hloc : Icc a b ×ˢ U ∈ 𝓝[Ici a ×ˢ U] p := by
      refine mem_nhdsWithin.2 ⟨Iio b ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨by simp [b], mem_univ _⟩, ?_⟩
      rintro ⟨t, y⟩ ⟨⟨ht, _⟩, hta, hy⟩
      exact ⟨⟨hta, le_of_lt ht⟩, hy⟩
    have hp' : p ∈ Icc a b ×ˢ U := ⟨⟨hpa, by simp [b]⟩, hpy⟩
    exact ((hcomb.congr heq).continuousWithinAt hp').mono_of_mem_nhdsWithin hloc
  have heq : ∀ x ∈ Ici a ×ˢ U, (∫ s in Ioi x.1, g s x.2) =
      (∫ s in Ioi a, g s x.2) - ∫ s in a..x.1, g s x.2 :=
    fun x hx => h.split hx.2 hx.1
  exact (h1.sub h2).congr (fun x hx => heq x hx) (heq p ⟨hpa, hpy⟩)

end Hilbert16.AdditivePrimitives
