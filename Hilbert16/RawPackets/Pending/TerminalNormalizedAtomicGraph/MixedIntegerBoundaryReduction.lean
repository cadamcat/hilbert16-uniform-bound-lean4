import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerGraphRoom
/-! # Complete bounded-second-clock mixed reductions from the actual source -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {N : MixedChargeNormalization S} {sequence : ℕ → Space a}
  {ξ : Space (mixedBoundedWParameterCount S)}

theorem mixed_integer_actual_cut_clock_product_tendsto (V : MixedIntegerActualCall C N sequence ξ) :
    Tendsto (fun n => (V.cut/N.clock (C.layout (sequence n)).1)*(C.layout (sequence n)).2.1)
      atTop (𝓝 0) := by
  have hδ : Tendsto (fun n => V.cut/N.clock (C.layout (sequence n)).1) atTop (𝓝 0) := by
    simpa only [mixedIntegerParameter,Fin.cons_zero] using (tendsto_pi_nhds.mp V.ordinary_converges) 0
  let j : Fin (mixedBoundedWParameterCount S) := (0 : Fin 1).castAdd _
  have hW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 (ξ j)) := by
    simpa only [mixedIntegerParameter,Fin.cons_succ,mixedBoundedWParameters,mixedBoundedWParameter,
      j,Fin.append_left] using (tendsto_pi_nhds.mp V.ordinary_converges) j.succ
  simpa only [zero_mul] using hδ.mul hW

end Hilbert16.RawPackets
