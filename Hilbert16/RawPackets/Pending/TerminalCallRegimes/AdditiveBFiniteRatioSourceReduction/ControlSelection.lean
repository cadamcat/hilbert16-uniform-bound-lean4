import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlFunctions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ScalarExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # Actual control limits for the finite additive expression family

The original logarithmic coefficient is selected in its closed admitted
range. The ratio limit and the fixed cut precede all scalar operations.
Source: 10-terminal.tex:530–555,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem control_sequence_subsequence {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hq : Tendsto (fun n => (C.layout (x n)).1) atTop atTop)
    (M : ℝ) (hM : Tendsto (fun n => additiveBActionLength C (x n) /
      (C.layout (x n)).1) atTop (𝓝 M)) (T : ℝ) :
    ∃ (σ : ℕ → ℕ) (δ : ℝ), StrictMono σ ∧ |δ| < 1 / 4 ∧ 0 ≤ M ∧
      Tendsto (fun n => controlArguments C (x (σ n)) T) atTop (𝓝 (controlCenter δ M)) := by
  have hb : ∀ n, (C.layout (x n)).2.2.1 ∈ Icc (-C.amplitude) C.amplitude := by
    intro n
    exact ⟨(abs_lt.mp (((C.admitted _).mp (hx n)).2.2.1)).1.le,
      (abs_lt.mp (((C.admitted _).mp (hx n)).2.2.1)).2.le⟩
  obtain ⟨δ, hδ, σ, hσ, hlim⟩ := isCompact_Icc.tendsto_subseq hb
  have hδbound : |δ| < 1 / 4 := (abs_le.mpr hδ).trans_lt
    (C.amplitude_small.trans_le (min_le_right _ _))
  have hMbound : 0 ≤ M := (show (0 : ℝ) ≤ 3 by norm_num).trans
    (ge_of_tendsto hM (Eventually.of_forall fun n => (additiveB_admitted_action_ratio C (hx n)).2.2.le))
  refine ⟨σ, δ, hσ, hδbound, hMbound, ?_⟩
  exact controlArguments_tendsto C (fun n => x (σ n)) (hq.comp hσ.tendsto_atTop)
    hlim (hM.comp hσ.tendsto_atTop) T

end Hilbert16.RawPackets.AdditiveBActionNormalization
