import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.FamilyCommonSafeColumns.Interval
import Hilbert16.Blueprint.Systems
import Hilbert16.SafeColumns.Collars
/-! # Uniform thresholds for exceptional collar estimates -/

noncomputable section

namespace Hilbert16.Blueprint.FamilyCommonSafeColumns

open Set Filter Hilbert16.SafeColumns

/-- Fixed numerical thresholds for the active exceptional regime. -/
theorem exists_collar_bounds (G B C δ L : ℝ) (Q : ℕ)
    (hδ : 0 < δ) (hL : 0 < L) :
    ∃ F₀ D₀ : ℝ, 1 ≤ F₀ ∧
      (∀ y, F₀ ≤ y → y ^ 7 ≤ Real.exp (y / 2)) ∧
      D₀ ≤ Real.exp (F₀ / 2) ∧
      ∀ D, D₀ ≤ D → 1 ≤ D ∧ G < D ∧
        2 * C * G * Real.exp B * D * Real.exp (-D) ≤ L / 4 ∧
        (4 * G ^ 2 * C * Real.exp B * 2 ^ (Q + 1)) *
          (D ^ (Q + 2) * Real.exp (-D)) ≤ 1 ∧
        (4 * G ^ 3 * Real.exp 1 * C * Real.exp B * 2 ^ (Q + 1)) *
          (D ^ (Q + 4) * Real.exp (-D)) ≤ δ / 2 := by
  have hDev : ∀ᶠ D in atTop, 1 ≤ D ∧ G < D ∧
      (2 * C * G * Real.exp B) * (D ^ 1 * Real.exp (-D)) ≤ L / 4 ∧
      (4 * G ^ 2 * C * Real.exp B * 2 ^ (Q + 1)) *
        (D ^ (Q + 2) * Real.exp (-D)) ≤ 1 ∧
      (4 * G ^ 3 * Real.exp 1 * C * Real.exp B * 2 ^ (Q + 1)) *
        (D ^ (Q + 4) * Real.exp (-D)) ≤ δ / 2 :=
    (eventually_ge_atTop 1).and ((eventually_gt_atTop G).and
      ((eventually_const_mul_pow_mul_exp_neg_le _ (L / 4) (by positivity) _).and
        ((eventually_const_mul_pow_mul_exp_neg_le _ 1 one_pos _).and
          (eventually_const_mul_pow_mul_exp_neg_le _ (δ / 2) (by positivity) _))))
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.mp hDev
  let D₀ := max D₁ 1
  have hD₀ : 0 < D₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hFev : ∀ᶠ y : ℝ in atTop, y ^ 7 ≤ Real.exp (y / 2) := by
    have h := eventually_const_mul_pow_mul_exp_neg_le 1 ((1 : ℝ) / 2 ^ 7) (by positivity) 7
    have h2 := (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 by norm_num)).eventually h
    filter_upwards [h2] with y hy
    simp only [id, one_mul] at hy
    have hE : 0 < Real.exp (y / 2) := Real.exp_pos _
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hE] at hy
    have e : y ^ 7 = 2 ^ 7 * (y / 2) ^ 7 := by ring
    rw [e]
    calc 2 ^ 7 * (y / 2) ^ 7 ≤ 2 ^ 7 * (1 / 2 ^ 7 * Real.exp (y / 2)) :=
          mul_le_mul_of_nonneg_left hy (by positivity)
      _ = Real.exp (y / 2) := by field_simp
  obtain ⟨F₁, hF₁⟩ := eventually_atTop.mp hFev
  let F₀ := max (max F₁ 1) (2 * Real.log D₀)
  refine ⟨F₀, D₀, (le_max_right _ _).trans (le_max_left _ _), ?_, ?_, ?_⟩
  · intro y hy
    exact hF₁ y ((le_max_left _ _).trans ((le_max_left _ _).trans hy))
  · calc D₀ = Real.exp (Real.log D₀) := (Real.exp_log hD₀).symm
         _ ≤ Real.exp (F₀ / 2) := by
           apply Real.exp_le_exp.mpr
           have := le_max_right (max F₁ 1) (2 * Real.log D₀)
           linarith
  · intro D hD
    simpa only [pow_one, mul_assoc] using hD₁ D ((le_max_left _ _).trans hD)

/-- Add uniform logarithm and real-time floors using the family's comparisons. -/
theorem exists_threshold {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (H : RateThreshold m)
    (hgate : ∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1)
    (hdiv : ∀ i e, e ∈ H.comparisons →
      Tendsto (e.1.eval (T.test i).path) atTop atTop) (F₀ U : ℝ) :
    ∃ H' : RateThreshold m,
      (∀ e ∈ H'.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      (∀ i e, e ∈ H'.comparisons → Tendsto (e.1.eval (T.test i).path) atTop atTop) ∧
      ∀ i u, H'.Ready (T.test i).path u → H.Ready (T.test i).path u ∧
        (∀ j, F₀ ≤ (T.test i).path.referenceLog j u) ∧
        ((T.test i).path.start < u → U ≤ u) := by
  let Z := max F₀ (Real.exp U)
  let H' : RateThreshold m := ⟨H.comparisons ++
    T.threshold.comparisons.map (fun e => (e.1, Z))⟩
  refine ⟨H', ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hgate e he
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      exact ⟨t, ht, rfl⟩
  · intro i e he
    rcases List.mem_append.mp he with he | he
    · exact hdiv i e he
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      exact T.comparisons_diverge i t ht
  · intro i u hu
    have hf : ∀ e ∈ T.threshold.comparisons, Z ≤ e.1.eval (T.test i).path u := by
      intro e he
      exact hu (e.1, Z) (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))
    have hlogs : ∀ j, Z ≤ (T.test i).path.referenceLog j u := by
      intro j
      obtain ⟨e, he, heq⟩ := T.logarithm_comparisons j
      simpa only [heq, RateExpression.eval] using hf e he
    refine ⟨fun e he => hu e (List.mem_append_left _ he),
      fun j => (le_max_left _ _).trans (hlogs j), ?_⟩
    intro hstart
    have hc := (le_max_right F₀ (Real.exp U)).trans (hlogs (T.test i).path.smallestNode)
    rw [(T.test i).path.smallest_log u hstart] at hc
    exact Real.exp_le_exp.mp hc

end Hilbert16.Blueprint.FamilyCommonSafeColumns
