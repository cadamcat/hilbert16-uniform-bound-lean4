import Hilbert16.AdditivePrimitives.ImproperParametric
import Hilbert16.AdditivePrimitives.InwardIntegral
import Hilbert16.Blueprint.Controls
/-! # Weighted tail integrals and parametric integrability from bounds -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.AdditivePrimitives
open scoped Topology

/- Proof sketch. (1) Nonnegative continuous integrand on `Ioi t` (`t ≥ q > 0`);
`integral_weighted_tail_le` (`InwardIntegral.lean:93`) bounds every `∫ s in t..R` by the same
constant, so `integrableOn_Ioi_of_intervalIntegral_norm_bounded` gives integrability and
`intervalIntegral_tendsto_integral_Ioi` with `le_of_tendsto` the bound. (2) For `y₀ ∈ U` pick
`δ > 0` with `closedBall y₀ δ ⊆ U`; the compact set `Icc a M ×ˢ closedBall y₀ δ` gives a bound
`K` of `‖g‖` (`IsCompact.exists_bound_of_continuousOn`; if `M < a` the set is empty); dominate
by `indicator (Icc a M) K + indicator (Ioi M) φ`, integrable on `Ioi a`. -/
/-- Weighted decaying powers are integrable at infinity with the inward
weighted bound; continuous analytic families dominated at infinity have the
parametric integrability data. -/
theorem tail_integral_facts :
    (∀ {q t a : ℝ} {S : ℕ}, 0 < q → q ≤ t → (S : ℝ) / 2 + 1 ≤ a →
      IntegrableOn (fun s => s ^ (-a - 1) * (1 + Real.log (s / q)) ^ S) (Ioi t) ∧
      ∫ s in Ioi t, s ^ (-a - 1) * (1 + Real.log (s / q)) ^ S ≤
        2 ^ S * (t ^ (-a) * (1 + Real.log (t / q)) ^ S)) ∧
    ∀ {m : ℕ} {U : Set (ComplexSpace m)} {g : ℝ → ComplexSpace m → ℂ} {a M : ℝ} {φ : ℝ → ℝ},
      IsOpen U → ContinuousOn (fun x : ℝ × ComplexSpace m => g x.1 x.2) (Ici a ×ˢ U) →
      (∀ s ∈ Ici a, AnalyticOnNhd ℂ (g s) U) → IntegrableOn φ (Ioi M) →
      (∀ s, M < s → ∀ y ∈ U, ‖g s y‖ ≤ φ s) → ImproperData U g a := by
  constructor
  · intro q t a S hq hqt ha
    let f : ℝ → ℝ := fun s => s ^ (-a - 1) * (1 + Real.log (s / q)) ^ S
    let B : ℝ := 2 ^ S * (t ^ (-a) * (1 + Real.log (t / q)) ^ S)
    have ht : 0 < t := lt_of_lt_of_le hq hqt
    have hcont : ContinuousOn f (Ici t) := by
      dsimp [f]
      apply ContinuousOn.mul
      · apply continuousOn_id.rpow_const
        intro s hs
        left
        exact ne_of_gt (lt_of_lt_of_le ht hs)
      · have hdiv : ContinuousOn (fun s : ℝ => s / q) (Ici t) :=
          continuousOn_id.div_const q
        have hlog : ContinuousOn (fun s : ℝ => Real.log (s / q)) (Ici t) := by
          apply Real.continuousOn_log.comp hdiv
          intro s hs
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          exact ne_of_gt (div_pos (lt_of_lt_of_le ht hs) hq)
        exact (continuousOn_const.add hlog).pow S
    have hnonneg : ∀ s ∈ Ici t, 0 ≤ f s := by
      intro s hs
      have hspos : 0 < s := lt_of_lt_of_le ht hs
      have hsq : 1 ≤ s / q := (one_le_div hq).2 (hqt.trans hs)
      dsimp [f]
      apply mul_nonneg
      · exact Real.rpow_nonneg (le_of_lt hspos) _
      · apply pow_nonneg
        have := Real.log_nonneg hsq
        linarith
    have hfi : ∀ R : ℝ, IntegrableOn f (Ioc t R) := by
      intro R
      exact (hcont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hnormeq : ∀ R : ℝ, t ≤ R →
        (∫ s in t..R, ‖f s‖) = ∫ s in t..R, f s := by
      intro R htR
      apply intervalIntegral.integral_congr_ae
      filter_upwards with s hs
      have hs' : s ∈ Icc t R := by
        rw [Set.uIoc_of_le htR] at hs
        exact ⟨hs.1.le, hs.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg s (mem_Ici.mpr hs'.1))]
    have hbound : ∀ R : ℝ, t ≤ R →
        (∫ s in t..R, ‖f s‖) ≤ B := by
      intro R htR
      calc
        (∫ s in t..R, ‖f s‖) = ∫ s in t..R, f s := hnormeq R htR
        _ ≤ B := by
          simpa [f, B] using integral_weighted_tail_le hq hqt htR ha
    have hfint : IntegrableOn f (Ioi t) := by
      apply integrableOn_Ioi_of_intervalIntegral_norm_bounded B t hfi tendsto_id
      filter_upwards [eventually_ge_atTop t] with R hRt
      exact hbound R hRt
    refine ⟨hfint, ?_⟩
    have hlim := intervalIntegral_tendsto_integral_Ioi t hfint tendsto_id
    have hboundInt : ∀ R : ℝ, t ≤ R → (∫ s in t..R, f s) ≤ B := by
      intro R hRt
      rw [← hnormeq R hRt]
      exact hbound R hRt
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop t] with R hRt
    simpa only [id_eq] using hboundInt R hRt
  · intro m U g a M φ hU hcont hanalytic hφ htail
    refine ⟨hU, hcont, hanalytic, ?_⟩
    intro y₀ hy₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y₀ hy₀
    have hδ : 0 < ε / 2 := half_pos hε
    have hclosed : Metric.closedBall y₀ (ε / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball
    let Kset : Set (ℝ × ComplexSpace m) := Icc a M ×ˢ Metric.closedBall y₀ (ε / 2)
    have hKset : IsCompact Kset := isCompact_Icc.prod (isCompact_closedBall _ _)
    have hKsub : Kset ⊆ Ici a ×ˢ U := prod_mono Icc_subset_Ici_self hclosed
    obtain ⟨K₀, hK₀⟩ := hKset.exists_bound_of_continuousOn (hcont.mono hKsub)
    let K : ℝ := max K₀ 0
    have hlocal : ∀ s ∈ Icc a M, ∀ y ∈ Metric.closedBall y₀ (ε / 2),
        ‖g s y‖ ≤ K := by
      intro s hs y hy
      have h := hK₀ (s, y) ⟨hs, hy⟩
      exact h.trans (le_max_left _ _)
    let ψ : ℝ → ℝ := fun s =>
      (Icc a M).indicator (fun _ => K) s + (Ioi M).indicator φ s
    have hcompact : IntegrableOn ((Icc a M).indicator (fun _ => K)) (Ioi a) := by
      rw [integrableOn_indicator_iff measurableSet_Icc]
      exact integrableOn_const (C := K)
        (hs := measure_ne_top_of_subset inter_subset_left measure_Icc_lt_top.ne)
        (hC := by finiteness)
    have htailInt : IntegrableOn ((Ioi M).indicator φ) (Ioi a) :=
      (hφ.integrable_indicator measurableSet_Ioi).integrableOn
    have hψ : IntegrableOn ψ (Ioi a) := by
      dsimp [ψ]
      exact hcompact.add htailInt
    have hψdom : ∀ s ∈ Ioi a, ∀ y ∈ Metric.closedBall y₀ (ε / 2),
        ‖g s y‖ ≤ ψ s := by
      intro s hs y hy
      by_cases hsM : s ≤ M
      · have hsIcc : s ∈ Icc a M := ⟨le_of_lt hs, hsM⟩
        have h := hlocal s hsIcc y hy
        simpa [ψ, hsIcc, not_lt.mpr hsM] using h
      · have hsM' : M < s := lt_of_not_ge hsM
        have h := htail s hsM' y (hclosed hy)
        have hsnot : s ∉ Icc a M := fun hs' => (not_le_of_gt hsM') hs'.2
        simpa [ψ, hsnot, hsM'] using h
    exact ⟨ε / 2, hδ, hclosed, ψ, hψ, hψdom⟩

end Hilbert16.AdditiveA
