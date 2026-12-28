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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedAdditiveACompleteReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedBoundedWField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedMixedFiniteReduction
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Actual integer-charge mixed fields at the selected terminal caller -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def MixedBoundedWIntegerFieldData {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (sequence : ℕ → Space a) (limit : Space a) : Prop :=
  ∃ W : ℝ, Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 W) ∧
    MixedBoundedWRateData S ∧ 0 ≤ W ∧
    Tendsto (fun n => mixedBoundedWParameters C (sequence n)) atTop
      (𝓝 (mixedBoundedWParameter S W (C.layout limit).2.2.1 (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2)) ∧
    Tendsto (fun n => K.input (sequence n)) atTop (𝓝 (C.layout limit).2.2.2.2.1) ∧
    ∃ (R : MixedBoundedWFieldRoom S (C.layout limit).2.2.2.2.1
      (mixedBoundedWParameter S W (C.layout limit).2.2.1 (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2))
      (N : MixedChargeNormalization S),
      Tendsto (fun n => N.clock (C.layout (sequence n)).1) atTop atTop ∧
      ∀ A : ℝ, Tendsto (fun n => N.clock (C.layout (sequence n)).1-2*A) atTop atTop ∧
        Tendsto (fun n => mixedIntegerParameter (A/N.clock (C.layout (sequence n)).1)
          (mixedBoundedWParameters C (sequence n))) atTop
          (𝓝 (R.integerSpec N).base.parameterCenter)

/-- The actual original independent field room supplies one fixed
integer charge scale and all fixed-cut clock/ordinary limits. The SAME
room supplies its exact shifted zero-base specification.
Source: 07-regular.tex:24–40; 10-terminal.tex:846–945,973–1029,1085–1105. -/
theorem mixed_bounded_W_integer_field_data {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (sequence : ℕ → Space a) (limit : Space a)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (data : MixedBoundedWOriginalFieldData C sequence limit) :
    MixedBoundedWIntegerFieldData C sequence limit := by
  obtain ⟨W,hW,rates,hW0,hparams,hinput,⟨R⟩⟩ := data
  obtain ⟨N⟩ := mixed_charge_normalization_exists S
  exact ⟨W,hW,rates,hW0,hparams,hinput,R,N,N.clock_large _ large,
    fun A => N.original_middle_limits C sequence large _ hparams A⟩

def PrimitiveMixedIntegerFieldControls {a : ℕ} (P : AdmittedPrimitive a)
    (sequence : ℕ → Space a) (limit : Space a) : Prop :=
  match P.model with
  | .mixed _ C => Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop ∨
      MixedBoundedWIntegerFieldData C sequence limit
  | _ => True

/-- The selected original inputs construct rational-charge normalization,
independent shifted zero-base fields and their actual limits. Every already
completed boundary reduction retains its SAME libraries and independent
call chambers. No field, charge list or source is supplied by the caller.
Source: 07-regular.tex:24–40; 10-terminal.tex:846–945,973–1029,1085–1105. -/
theorem primitive_selected_mixed_integer_field_alternative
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
        PrimitiveMixedIntegerFieldControls P sequence ordinaryLimit) := by
  rcases primitive_selected_mixed_bounded_W_field_alternative finiteRatio P sequence admitted limits ratioLimit
    ordinaryLimit ordinaryConverges words with hdone | ⟨remaining,controls⟩
  · exact Or.inl hdone
  · refine Or.inr ⟨remaining, ?_⟩
    rcases P with ⟨K, model, library, stateRoom, working⟩
    cases model with
    | additiveA S C => trivial
    | additiveB S C => trivial
    | layer S C => trivial
    | stable S C => trivial
    | mixed S C =>
        rcases controls with hW | data
        · exact Or.inl hW
        · exact Or.inr (mixed_bounded_W_integer_field_data C sequence ordinaryLimit remaining.2 data)

end Hilbert16.RawPackets
