import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOperation
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
/-! # Both endpoint operations at a previously fixed cut -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

/-- The same already fixed cut is used for both endpoint operations.
Only subsequences are selected, so every prior source and cut is retained.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem layer_fixed_cut_endpoint_operations {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (working : (PrimitiveCertificate.layer S C).WorkingRoom)
    (A : ℝ) (hA : 0 < A) (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧
      ∃ op : Bool → BoundedAnalyticOperation
        (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))),
        ∀ left : Bool,
          (layerEquiv S.left.count S.right.count S.ordinaryDimension (op left).center).1 = 0 ∧
          Tendsto (fun n => layerStripOrdinaryArguments C A left (sequence (σ n)))
            atTop (𝓝 (op left).center) ∧
          (∀ x ∈ K.domain, A ≤ (C.layout x).1 →
            layerStripOrdinaryArguments C A left x ∈ ball (op left).center (op left).radius →
            (op left).value (layerStripOrdinaryArguments C A left x) =
              K.solution x (layerStripTime A left (C.layout x).1⁻¹ 1)) ∧
          Tendsto (fun n => K.solution (sequence (σ n))
            (layerStripTime A left (C.layout (sequence (σ n))).1⁻¹ 1))
            atTop (𝓝 ((op left).value (op left).center)) := by
  obtain ⟨σ, hσ, L, hLclock, hLargs, hLidentity, hLvalue⟩ :=
    layer_large_clock_strip_operation C working A true hA sequence admitted large
  obtain ⟨τ, hτ, R, hRclock, hRargs, hRidentity, hRvalue⟩ :=
    layer_large_clock_strip_operation C working A false hA (sequence ∘ σ)
      (fun n => admitted (σ n)) (large.comp hσ.tendsto_atTop)
  refine ⟨σ ∘ τ, hσ.comp hτ, (fun left => if left then L else R), ?_⟩
  intro left
  cases left
  · exact ⟨hRclock, hRargs, hRidentity, hRvalue⟩
  · exact ⟨hLclock, hLargs.comp hτ.tendsto_atTop, hLidentity, hLvalue.comp hτ.tendsto_atTop⟩

end Hilbert16.RawPackets
