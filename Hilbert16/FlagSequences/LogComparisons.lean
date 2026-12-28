import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagSequences.HeightBounds
import Hilbert16.FlagSequences.HeightDecisions
import Hilbert16.FlagSequences.InsertionHeights
/-!
# Logarithmic comparisons used in finite saturation

A scale is selected either with negligible logarithm or with a positive
logarithmic lower bound. These bounds survive the exact subsequence maps
of flag extensions.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- A positive lower comparison of logarithms, with a fixed real constant. -/
def LowerLog (f T : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ q in atTop, c * Real.log (T q) ≤ Real.log (f q)

/-- Lower logarithmic comparisons survive increasing subsequences. -/
theorem LowerLog.subsequence {f T : ℕ → ℝ} (h : LowerLog f T)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) : LowerLog (f ∘ σ) (T ∘ σ) := by
  obtain ⟨c, hc, hbound⟩ := h
  exact ⟨c, hc, hσ.tendsto_atTop.eventually hbound⟩

/-- A positive logarithmic lower bound is incompatible with a negligible
logarithmic ratio to a divergent reference. -/
theorem LowerLog.not_smallLog {f T : ℕ → ℝ} (h : LowerLog f T)
    (hT : Tendsto T atTop atTop) : ¬ SmallLog f T := by
  obtain ⟨c, hc, hbound⟩ := h
  intro hsmall
  obtain ⟨q, hq, hTq, hsmallq⟩ := (hbound.and
    (((Real.tendsto_log_atTop.comp hT).eventually_gt_atTop 0).and
      (hsmall.eventually (gt_mem_nhds hc)))).exists
  exact (not_lt_of_ge ((le_div_iff₀ hTq).mpr hq)) hsmallq

/-- The conversion test can be selected with an actual positive lower
constant whenever it does not stop at a negligible logarithm.
Source: 02-flags.tex:17–23,132–156,165–177. -/
theorem select_log_comparison {f T : ℕ → ℝ}
    (hf : Tendsto f atTop atTop) (hT : Tendsto T atTop atTop) :
    ∃ (σ : ℕ → ℕ) (_hσ : StrictMono σ),
      SmallLog (f ∘ σ) (T ∘ σ) ∨ LowerLog (f ∘ σ) (T ∘ σ) := by
  classical
  by_cases hsmall : SmallLog f T
  · exact ⟨id, strictMono_id, Or.inl hsmall⟩
  · have hnonnegative : ∀ᶠ q in atTop,
        0 ≤ Real.log (f q) / Real.log (T q) := by
      filter_upwards [hf.eventually_ge_atTop 1, hT.eventually_ge_atTop 1] with q hfq hTq
      exact div_nonneg (Real.log_nonneg hfq) (Real.log_nonneg hTq)
    have hfrequent : ∃ c : ℝ, 0 < c ∧
        ∃ᶠ q in atTop, c ≤ Real.log (f q) / Real.log (T q) := by
      by_contra h
      apply hsmall
      apply tendsto_order.mpr
      constructor
      · intro a ha
        exact hnonnegative.mono (fun _ hq => ha.trans_le hq)
      · intro c hc
        have hn : ¬ ∃ᶠ q in atTop, c ≤ Real.log (f q) / Real.log (T q) :=
          fun hq => h ⟨c, hc, hq⟩
        exact (not_frequently.mp hn).mono (fun _ hq => lt_of_not_ge hq)
    obtain ⟨c, hc, hfrequent⟩ := hfrequent
    have hlogT := (Real.tendsto_log_atTop.comp hT).eventually_gt_atTop 0
    obtain ⟨σ, hσ, hvalues⟩ := extraction_of_frequently_atTop
      (hfrequent.and_eventually hlogT)
    refine ⟨σ, hσ, Or.inr ⟨c, hc, Eventually.of_forall ?_⟩⟩
    intro q
    exact (le_div_iff₀ (hvalues q).2).mp (hvalues q).1

/-- A constant in a finite-height upper bound is absorbed by one more
exponential iterate. Source: 02-flags.tex:63–71,139–145. -/
theorem HeightBound.eventual_tower {f T : ℕ → ℝ} {N : ℕ}
    (h : HeightBound f T N) (hT : Tendsto T atTop atTop) :
    ∀ᶠ q in atTop, f q ≤ (Real.exp^[N + 1]) (T q) := by
  obtain ⟨C, hC, hbound⟩ := h
  have hbase := tendsto_exp_iterate hT N
  have hexp : Tendsto (fun q => Real.exp ((Real.exp^[N]) (T q)) /
      (Real.exp^[N]) (T q)) atTop atTop := by
    simpa only [Function.comp_def, pow_one] using
      (Real.tendsto_exp_div_pow_atTop 1).comp hbase
  filter_upwards [hbound, hbase.eventually_gt_atTop 0, hexp.eventually_ge_atTop C]
    with q hq hp he
  rw [Function.iterate_succ_apply']
  exact hq.trans ((le_div_iff₀ hp).mp he)

/-- A positive lower logarithmic comparison bounds the reference by one
exponential of the compared divergent scale.
Source: 02-flags.tex:150–156,165–177. -/
theorem LowerLog.reference_tower {f T : ℕ → ℝ}
    (h : LowerLog f T) (hf : Tendsto f atTop atTop) (hT : Tendsto T atTop atTop) :
    ∀ᶠ q in atTop, T q ≤ Real.exp (f q) := by
  obtain ⟨c, hc, hbound⟩ := h
  have hlog : Tendsto (fun q => Real.log (f q) / f q) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hf
  filter_upwards [hbound, hf.eventually_gt_atTop 0, hT.eventually_gt_atTop 0,
    hlog.eventually (gt_mem_nhds hc)] with q hq hfq hTq hlogq
  have hle : Real.log (T q) ≤ f q := by
    have hlogle := (div_lt_iff₀ hfq).mp hlogq
    nlinarith
  calc
    T q = Real.exp (Real.log (T q)) := (Real.exp_log hTq).symm
    _ ≤ Real.exp (f q) := Real.exp_le_exp.mpr hle

/-- An upper finite height and a positive logarithmic lower bound put two
actual scales in the same height block.
Source: 02-flags.tex:51–71,150–156. -/
theorem sameHeight_of_heightBound_lowerLog {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {i j : Fin m} {N : ℕ}
    (hu : HeightBound (fun q => A.scale q i) (fun q => A.scale q j) N)
    (hl : LowerLog (fun q => A.scale q i) (fun q => A.scale q j)) :
    SameHeight A i j := by
  exact ⟨⟨N + 1, hu.eventual_tower (A.diverges j)⟩,
    ⟨1, hl.reference_tower (A.diverges i) (A.diverges j)⟩⟩

#print axioms LowerLog.subsequence
#print axioms LowerLog.not_smallLog
#print axioms select_log_comparison
#print axioms HeightBound.eventual_tower
#print axioms LowerLog.reference_tower
#print axioms sameHeight_of_heightBound_lowerLog

end Hilbert16.FlagSequences
