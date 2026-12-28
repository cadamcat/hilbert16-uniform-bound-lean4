import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalRatioSelection
/-! # Finite original clocks reconstructed from a selected clock ratio -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- A finite first clock and finite clock ratio give a finite second
clock on the actual admitted sequence. The original admission supplies
the nonzero denominator. Source: 11-counting.tex:724–778. -/
theorem primitive_finite_ratio_second_clock_limit {a : ℕ} (P : AdmittedPrimitive a)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ P.kernel.domain)
    (q r : ℝ) (hfirst : Tendsto (fun n => P.model.clock 0 (sequence n)) atTop (𝓝 q))
    (hratio : Tendsto (fun n => P.model.clock 1 (sequence n) / P.model.clock 0 (sequence n))
      atTop (𝓝 r)) :
    Tendsto (fun n => P.model.clock 1 (sequence n)) atTop (𝓝 (r * q)) := by
  apply (hratio.mul hfirst).congr'
  apply Eventually.of_forall
  intro n
  exact div_mul_cancel₀ _ (primitive_admitted_clock_bounds P.model _ (admitted n)).1.ne'

end Hilbert16.RawPackets
