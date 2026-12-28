import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagSequences.FreeNodeResolution
import Hilbert16.FlagSequences.HeightBounds
import Hilbert16.FlagSequences.LogComparisons
/-!
# Dependent and free logarithmic cuts

A negligible free logarithm remains negligible compared with any logarithm
that has a positive lower comparison to the same reference. In an ordered
scale family this also forces the dependent node to occur first.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Earlier ordered scales have logarithms at least as large, eventually. -/
theorem lowerLog_of_index_le {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) {i j : Fin m} (hij : i ≤ j) :
    LowerLog (fun q => A.scale q i) (fun q => A.scale q j) := by
  refine ⟨1, by norm_num, ?_⟩
  rcases lt_or_eq_of_le hij with hij | rfl
  · filter_upwards [(A.hierarchy i j hij).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with q hq
    have hscale : A.scale q j ≤ A.scale q i := by
      simpa only [one_mul] using ((div_lt_iff₀ (A.positive q i)).mp hq).le
    simpa only [one_mul] using Real.log_le_log (A.positive q j) hscale
  · exact Eventually.of_forall (fun q => by simp only [one_mul]; exact le_rfl)

/-- Transfer a negligible logarithm from a reference to a logarithm bounded
below by a positive multiple of that reference logarithm.
Source: 02-flags.tex:150–156,165–177. -/
theorem smallLog_of_lowerLog {f R T : ℕ → ℝ}
    (hsmall : SmallLog f T) (hlower : LowerLog R T)
    (hf : Tendsto f atTop atTop) (hR : Tendsto R atTop atTop)
    (hT : Tendsto T atTop atTop) : SmallLog f R := by
  obtain ⟨c, hc, hbound⟩ := hlower
  have hupper : Tendsto (fun q => (Real.log (f q) / Real.log (T q)) / c)
      atTop (𝓝 0) := by
    simpa only [zero_div] using hsmall.div_const c
  apply squeeze_zero' ?_ ?_ hupper
  · filter_upwards [hf.eventually_ge_atTop 1, hR.eventually_ge_atTop 1] with q hfq hRq
    exact div_nonneg (Real.log_nonneg hfq) (Real.log_nonneg hRq)
  · filter_upwards [hbound, hf.eventually_ge_atTop 1,
      (Real.tendsto_log_atTop.comp hT).eventually_gt_atTop 0] with q hq hfq hTq
    rw [div_div]
    apply div_le_div_of_nonneg_left (Real.log_nonneg hfq) (mul_pos hTq hc)
    simpa only [mul_comm, Function.comp_def] using hq

/-- A negligible logarithmic ratio points strictly down the ordered flag.
Source: 02-flags.tex:150–156. -/
theorem smallLog_implies_after {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {i j : Fin m}
    (hsmall : SmallLog (fun q => A.scale q j) (fun q => A.scale q i)) : i < j := by
  by_contra hnot
  have hji : j ≤ i := le_of_not_gt hnot
  have hscale : ∀ᶠ q in atTop, A.scale q i ≤ A.scale q j := by
    rcases lt_or_eq_of_le hji with hlt | rfl
    · filter_upwards [(A.hierarchy j i hlt).eventually
        (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with q hq
      simpa only [one_mul] using ((div_lt_iff₀ (A.positive q j)).mp hq).le
    · exact Eventually.of_forall (fun _ => le_rfl)
  obtain ⟨q, hq, hlogq, hsmallq⟩ := (hscale.and
    (((Real.tendsto_log_atTop.comp (A.diverges i)).eventually_gt_atTop 0).and
      (hsmall.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))))).exists
  have hlogle := Real.log_le_log (A.positive q i) hq
  have hlt := (div_lt_iff₀ hlogq).mp hsmallq
  have hlt' : Real.log (A.scale q j) < Real.log (A.scale q i) := by
    simpa only [one_mul, Function.comp_def] using hlt
  exact (not_lt_of_ge hlogle) hlt'

/-- The two reference comparisons give the full dependent/free cut,
including its order assertion, for the actual scale values.
Source: 02-flags.tex:150–156,165–177. -/
theorem reference_logarithmic_cut {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {i j : Fin m} {T : ℕ → ℝ}
    (hT : Tendsto T atTop atTop)
    (hfree : SmallLog (fun q => A.scale q j) T)
    (hdependent : LowerLog (fun q => A.scale q i) T) :
    i < j ∧ SmallLog (fun q => A.scale q j) (fun q => A.scale q i) := by
  have hsmall := smallLog_of_lowerLog hfree hdependent (A.diverges j) (A.diverges i) hT
  exact ⟨smallLog_implies_after hsmall, hsmall⟩

#print axioms smallLog_of_lowerLog
#print axioms lowerLog_of_index_le
#print axioms smallLog_implies_after
#print axioms reference_logarithmic_cut

end Hilbert16.FlagSequences
