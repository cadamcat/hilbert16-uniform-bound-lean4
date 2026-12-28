import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripOperation
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Both mixed endpoint operations retain one previously fixed cut -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

/-- Both ordinary endpoint operations are constructed at the SAME already
fixed integer scale and cut. Only further subsequences are selected, so
the previously chosen middle source and its rooms remain fixed.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem mixed_fixed_cut_endpoint_operations {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (A : ℝ) (hA : 0 < A) (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (W : ℝ) (finite : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 W)) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧
      ∃ op : Bool → BoundedAnalyticOperation (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension))))),
        ∀ left : Bool,
          (mixedEquiv S.left.count S.right.count S.ordinaryDimension (op left).center).1 = A*(N.scale : ℝ) ∧
          (mixedEquiv S.left.count S.right.count S.ordinaryDimension (op left).center).2.1 = 0 ∧
          Tendsto (fun n => mixedStripOrdinaryArguments C N A left (sequence (σ n))) atTop (𝓝 (op left).center) ∧
          (∀ x ∈ K.domain, A ≤ N.clock (C.layout x).1 →
            mixedStripOrdinaryArguments C N A left x ∈ ball (op left).center (op left).radius →
            (op left).value (mixedStripOrdinaryArguments C N A left x) =
              K.solution x (layerStripTime A left (N.clock (C.layout x).1)⁻¹ 1)) ∧
          Tendsto (fun n => K.solution (sequence (σ n))
            (layerStripTime A left (N.clock (C.layout (sequence (σ n))).1)⁻¹ 1))
            atTop (𝓝 ((op left).value (op left).center)) := by
  obtain ⟨σ,hσ,L,hLclock,hLslow,hLargs,hLidentity,hLvalue⟩ :=
    mixed_large_clock_strip_operation C N working A true hA sequence admitted large W finite
  obtain ⟨τ,hτ,R,hRclock,hRslow,hRargs,hRidentity,hRvalue⟩ :=
    mixed_large_clock_strip_operation C N working A false hA (sequence ∘ σ)
      (fun n => admitted (σ n)) (large.comp hσ.tendsto_atTop) W (finite.comp hσ.tendsto_atTop)
  refine ⟨σ ∘ τ,hσ.comp hτ,(fun left => if left then L else R),?_⟩
  intro left
  cases left
  · exact ⟨hRclock,hRslow,hRargs,hRidentity,hRvalue⟩
  · exact ⟨hLclock,hLslow,hLargs.comp hτ.tendsto_atTop,hLidentity,hLvalue.comp hτ.tendsto_atTop⟩

end Hilbert16.RawPackets
