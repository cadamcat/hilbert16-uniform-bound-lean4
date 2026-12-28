import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveInfiniteRatioClocks
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedActionReduction
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Actual infinite-ratio clock data after the finite additive reductions -/

set_option autoImplicit false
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

/-- Original admission and the selected clocks produce every additive
large-regime datum after resolving the finite-ratio cases. No additional
clock, ratio, ordinary-limit or source hypothesis is introduced at the
original caller. Source: 10-terminal.tex:319–347,517–555,973–1029;
11-counting.tex:724–778,838–871. -/
theorem primitive_selected_infinite_ratio_reduction_alternative
    (finiteRatio : AdditiveBFiniteRatioSourceReductionStatement)
    {a : ℕ} (P : AdmittedPrimitive a) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ P.kernel.domain)
    (limits : ∀ i : Fin 2,
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto (fun n => P.model.clock i (sequence n)) atTop (𝓝 r)) ∨
        Tendsto (fun n => P.model.clock i (sequence n)) atTop atTop))
    (ratioLimit :
      ((∃ r : ℝ, 0 ≤ r ∧ Tendsto
        (fun n => P.model.clock 1 (sequence n) / P.model.clock 0 (sequence n)) atTop (𝓝 r)) ∨
        Tendsto (fun n => P.model.clock 1 (sequence n) / P.model.clock 0 (sequence n)) atTop atTop))
    (words : Finset (List (Fin a))) :
    (∃ R : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R))) ∨
      PrimitiveRemainingInfiniteRatioRegime P sequence := by
  rcases primitive_selected_action_reduction_alternative finiteRatio P sequence admitted limits ratioLimit words with
    hdone | hremaining
  · exact Or.inl hdone
  · apply Or.inr
    rcases P with ⟨K, model, library, stateRoom, working⟩
    cases model with
    | layer S C => exact (show False from hremaining.1).elim
    | stable S C => exact (show False from hremaining.1).elim
    | mixed S C => exact hremaining.2
    | additiveA S C =>
        have inner (n : ℕ) : C.threshold < (C.layout (sequence n)).1 :=
          ((C.admitted _).mp (admitted n)).1
        have data := additive_infinite_ratio_affine_gaps
          (fun n => (C.layout (sequence n)).1) (fun n => (C.layout (sequence n)).2.1)
          C.threshold C.threshold_large inner hremaining.1
        exact ⟨hremaining.1, additive_selected_inner_clock _ C.threshold C.threshold_large
          inner (limits 0), data.1, data.2.1, data.2.2⟩
    | additiveB S C =>
        have inner (n : ℕ) : C.threshold < (C.layout (sequence n)).1 :=
          ((C.admitted _).mp (admitted n)).1
        have data := additive_infinite_ratio_affine_gaps
          (fun n => (C.layout (sequence n)).1) (fun n => (C.layout (sequence n)).2.1)
          C.threshold C.threshold_large inner hremaining.1
        exact ⟨hremaining.1, additive_selected_inner_clock _ C.threshold C.threshold_large
          inner (limits 0), data.1, data.2.1, data.2.2⟩

end Hilbert16.RawPackets
