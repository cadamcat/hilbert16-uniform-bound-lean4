import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFastIncrement
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerGrowingCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MovingFastCutLimit
/-! # The actual original input state at the logarithmic fast cut -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

/-- The growing-cut input has the same limit as the actual initial fast
half-line. Its physical cut tends to zero, with no further subsequence.
Source: 07-regular.tex:68–81; 10-terminal.tex:973–1029. -/
theorem layer_original_growing_input_limit {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (r : ℝ) (hr : 0 < r) (hrS : r < S.base.stateBound)
    (state : ∀ x ∈ K.domain, ∀ t ∈ Icc (0 : ℝ) 1,
      |K.solution x t - S.base.stateCenter| ≤ r)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (z : ℝ → ℝ) (v : ℝ)
    (fixed : ∀ A : ℝ, 0 < A → Tendsto
      (fun n => K.solution (sequence n) (A / (C.layout (sequence n)).1) - S.base.stateCenter)
      atTop (𝓝 (z A))) (endpoint : Tendsto z atTop (𝓝 v)) :
    Tendsto (fun n => K.solution (sequence n)
      (layerGrowingCut (C.layout (sequence n)).1 / (C.layout (sequence n)).1) - S.base.stateCenter)
      atTop (𝓝 v) := by
  obtain ⟨B, N, hB, hN, hi⟩ := layer_original_fast_increment C r hr hrS state
  obtain ⟨hU, hδ, hright, hsmall, hsafe⟩ :=
    layerGrowingCut_limits (fun n => (C.layout (sequence n)).1) large
  apply scalar_moving_fast_cut_limit (fun n => (C.layout (sequence n)).1)
    (fun n => layerGrowingCut (C.layout (sequence n)).1)
    (fun n u => K.solution (sequence n) (u / (C.layout (sequence n)).1) - S.base.stateCenter)
    z v B N hU hδ hright fixed endpoint
  intro n A u hA hAu hu
  have h := hi (sequence n) (admitted n) A u hA hAu hu
  convert h using 1 <;> congr 1 <;> ring

end Hilbert16.RawPackets
