import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalClockSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalNonclockCompactness
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalNonclockSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalRatioSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RatioLimitSelection
/-! # Actual primary clocks, ratio and ordinary limits for one admitted kernel -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Admission selects the two clocks, their actual ratio, and the entire
ordinary tuple on one subsequence. No limit tuple or regime is supplied.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871. -/
theorem primitive_admitted_clock_ordinary_subsequence {a : ℕ}
    (P : AdmittedPrimitive a) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ P.kernel.domain) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ limit : Space a,
      Tendsto (fun n => P.model.withoutClocks (sequence (σ n))) atTop (𝓝 limit) ∧
      (∀ i : Fin 2, (∃ r : ℝ, 0 ≤ r ∧ Tendsto
        (fun n => P.model.clock i (sequence (σ n))) atTop (𝓝 r)) ∨
          Tendsto (fun n => P.model.clock i (sequence (σ n))) atTop atTop) ∧
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto
        (fun n => P.model.clock 1 (sequence (σ n))/P.model.clock 0 (sequence (σ n))) atTop (𝓝 r)) ∨
          Tendsto (fun n => P.model.clock 1 (sequence (σ n))/P.model.clock 0 (sequence (σ n))) atTop atTop) := by
  let f : Fin 3 → ℕ → ℝ := ![fun n => P.model.clock 0 (sequence n),
    fun n => P.model.clock 1 (sequence n),
    fun n => P.model.clock 1 (sequence n)/P.model.clock 0 (sequence n)]
  have hn (i : Fin 3) (n : ℕ) : 0 ≤ f i n := by
    have hp := primitive_admitted_clock_bounds P.model (sequence n) (admitted n)
    fin_cases i
    · exact hp.1.le
    · exact hp.2
    · exact div_nonneg hp.2 hp.1.le
  obtain ⟨σ,hσ,hlimits⟩ := nonnegative_ratios_common_limits f hn
  obtain ⟨B,hB,hmem⟩ := primitive_withoutClocks_compact P.model
  obtain ⟨limit,_,τ,hτ,hconv⟩ := hB.tendsto_subseq (fun n => hmem _ (admitted (σ n)))
  have h0 := hlimits 0
  have h1 := hlimits 1
  have hr := hlimits 2
  simp only [f,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Function.comp_def] at h0 h1 hr
  refine ⟨σ ∘ τ,hσ.comp hτ,limit,hconv,?_,nonnegative_clock_limit_reindex hr τ hτ⟩
  intro i
  fin_cases i
  · exact nonnegative_clock_limit_reindex h0 τ hτ
  · exact nonnegative_clock_limit_reindex h1 τ hτ

end Hilbert16.RawPackets
