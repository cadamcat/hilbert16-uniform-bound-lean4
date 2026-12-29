import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedActionReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveInfiniteRatioClocks
/-! # Actual infinite-ratio clock data after the finite additive reductions -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The unresolved additive corners retain their full large-clock regime,
all fixed affine gap limits, and the vanishing inverse ratio. These are
sequence facts; independent chamber admission still belongs to the
subsequent source construction. -/
def PrimitiveRemainingInfiniteRatioRegime {a : ℕ} (P : AdmittedPrimitive a)
    (sequence : ℕ → Space a) : Prop :=
  let q := fun n => P.model.clock 0 (sequence n)
  let Q := fun n => P.model.clock 1 (sequence n)
  match P.model with
  | .layer _ _ | .stable _ _ => False
  | .additiveA _ _ | .additiveB _ _ =>
      Tendsto (fun n => Q n / q n) atTop atTop ∧
        (Tendsto q atTop atTop ∨ ∃ r : ℝ, 1 < r ∧ Tendsto q atTop (𝓝 r)) ∧
        (∀ c : ℝ, Tendsto (fun n => Q n - c * q n) atTop atTop) ∧
        Tendsto (fun n => q n / Q n) atTop (𝓝 0) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ n, 1 + ε ≤ q n
  | .mixed _ _ => ∃ i : Fin 2, Tendsto (fun n => P.model.clock i (sequence n)) atTop atTop

end Hilbert16.RawPackets
