import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWActualDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedAdditiveACompleteReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedFiniteReduction
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Actual bounded-clock mixed gauge fields at the selected caller -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def MixedBoundedWOriginalFieldData {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (sequence : ℕ → Space a) (limit : Space a) : Prop :=
  ∃ W : ℝ, Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 W) ∧
    MixedBoundedWRateData S ∧ 0 ≤ W ∧
    Tendsto (fun n => mixedBoundedWParameters C (sequence n)) atTop
      (𝓝 (mixedBoundedWParameter S W (C.layout limit).2.2.1 (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2)) ∧
    Tendsto (fun n => K.input (sequence n)) atTop (𝓝 (C.layout limit).2.2.2.2.1) ∧
    Nonempty (MixedBoundedWFieldRoom S (C.layout limit).2.2.2.2.1
      (mixedBoundedWParameter S W (C.layout limit).2.2.1 (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2))

def PrimitiveMixedBoundedWFieldControls {a : ℕ} (P : AdmittedPrimitive a)
    (sequence : ℕ → Space a) (ordinaryLimit : Space a) : Prop :=
  match P.model with
  | .mixed _ C => Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop ∨
      MixedBoundedWOriginalFieldData C sequence ordinaryLimit
  | _ => True

/-- The original selected second clock either diverges or produces the
bounded-clock independent gauge field, with all original coefficient
limits. No source, field room or limiting state is supplied by the caller.
Source: 08-mixed.tex:3–39; 10-terminal.tex:973–1029,1085–1105. -/
theorem primitive_selected_mixed_bounded_W_field_alternative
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
    (ordinaryLimit : Space a)
    (ordinaryConverges : Tendsto (fun n => P.model.withoutClocks (sequence n)) atTop (𝓝 ordinaryLimit))
    (words : Finset (List (Fin a))) :
    (∃ R : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryChartCohortSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R))) ∨
      (PrimitiveRemainingInfiniteMixedSourceRegime P sequence ∧
        PrimitiveMixedBoundedWFieldControls P sequence ordinaryLimit) := by
  rcases primitive_selected_mixed_finite_reduction_alternative finiteRatio P sequence admitted limits ratioLimit
    ordinaryLimit ordinaryConverges words with hdone | remaining
  · exact Or.inl hdone
  · apply Or.inr
    refine ⟨remaining, ?_⟩
    rcases P with ⟨K, model, library, stateRoom, working⟩
    cases model with
    | additiveA S C => exact (show False from remaining.1).elim
    | additiveB S C => trivial
    | layer S C => exact (show False from remaining.1).elim
    | stable S C => exact (show False from remaining.1).elim
    | mixed S C =>
        have hlimits : (∃ W : ℝ, 0 ≤ W ∧ Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 W)) ∨
            Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop := by
          simpa [PrimitiveCertificate.clock] using limits 1
        rcases hlimits with ⟨W, _, hW⟩ | hW
        · obtain ⟨rates, hW0, hparams, hinput, hroom⟩ := mixed_bounded_W_original_field_room C sequence admitted
            ordinaryLimit ordinaryConverges remaining.2 W hW
          exact Or.inr ⟨W, hW, rates, hW0, hparams, hinput, hroom⟩
        · exact Or.inl hW

end Hilbert16.RawPackets
