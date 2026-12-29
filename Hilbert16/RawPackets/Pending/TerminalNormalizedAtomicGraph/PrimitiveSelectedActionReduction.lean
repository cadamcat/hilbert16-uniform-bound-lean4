import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ComposedKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedRatioReduction
/-! # Original selected ratios resolve both finite-ratio additive families -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Both additive families retain only their infinite clock-ratio corners;
the mixed family retains its selected divergent primary clocks. -/
def PrimitiveRemainingActionRegime {a : ℕ} (P : AdmittedPrimitive a)
    (sequence : ℕ → Space a) : Prop :=
  (match P.model with
    | .layer _ _ | .stable _ _ => False
    | .additiveA _ _ | .additiveB _ _ =>
        Tendsto (fun q => P.model.clock 1 (sequence q) / P.model.clock 0 (sequence q)) atTop atTop
    | .mixed _ _ => True) ∧
    ∃ i : Fin 2, Tendsto (fun q => P.model.clock i (sequence q)) atTop atTop

end Hilbert16.RawPackets
