import Hilbert16.OneRateLayers.Pending.TsumAnalytic
/-! # Analyticity of countably indexed normally convergent sums -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.OneRateLayers

theorem countable_tsum_analytic {ι E : Type*} [Countable ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U)
    {f : ι → E → ℂ} (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) {b : ι → ℝ} (hbs : Summable b)
    (hb : ∀ i, ∀ z ∈ U, ‖f i z‖ ≤ b i) : AnalyticOnNhd ℂ (fun z => ∑' i, f i z) U := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let F : ℕ → E → ℂ := fun n z => if h : ∃ i, e i = n then f h.choose z else 0
  let u : ℕ → ℝ := fun n => if h : ∃ i, e i = n then b h.choose else 0
  have hF : ∀ i, F (e i) = f i := by
    intro i
    funext z
    have h : ∃ j, e j = e i := ⟨i, rfl⟩
    simp only [F, dif_pos h]
    rw [he h.choose_spec]
  have hu : ∀ i, u (e i) = b i := by
    intro i
    have h : ∃ j, e j = e i := ⟨i, rfl⟩
    simp only [u, dif_pos h]
    rw [he h.choose_spec]
  have hz : ∀ n, n ∉ Set.range e → u n = 0 := by
    intro n hn
    have h : ¬ ∃ i, e i = n := fun ⟨i, hi⟩ => hn ⟨i, hi⟩
    simp only [u, dif_neg h]
  have hsum : Summable u := by
    refine (he.summable_iff fun n hn => hz n hn).1 ?_
    simpa [Function.comp_def, hu] using hbs
  have hFan : ∀ n, AnalyticOnNhd ℂ (F n) U := by
    intro n
    by_cases h : ∃ i, e i = n
    · simp only [F, dif_pos h]
      exact hf _
    · simp only [F, dif_neg h]
      exact analyticOnNhd_const
  have hbnd : ∀ n, ∀ z ∈ U, ‖F n z‖ ≤ u n := by
    intro n z hzU
    by_cases h : ∃ i, e i = n
    · obtain ⟨i, rfl⟩ := h
      rw [hF i, hu i]
      exact hb i z hzU
    · simp [F, u, h]
  have han := analyticOnNhd_tsum_of_bound hU hFan hsum hbnd
  have heq : (fun z => ∑' n, F n z) = fun z => ∑' i, f i z := by
    funext z
    have hsupp : Function.support (fun n => F n z) ⊆ Set.range e := by
      intro n hn
      by_contra hcon
      apply hn
      have hnot : ¬ ∃ i, e i = n := fun ⟨i, hi⟩ => hcon ⟨i, hi⟩
      simp only [F, dif_neg hnot]
    have key := he.tsum_eq hsupp
    simp only [hF] at key
    exact key.symm
  rw [← heq]
  exact han

end Hilbert16.MixedLayers.MixedChargeExpansion
