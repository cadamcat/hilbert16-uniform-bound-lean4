import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBothLargeRatioData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedActualCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedActualEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedStateSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedDampedLast
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedDampedPrepared
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Damped both-large mixed reduction

Both clocks diverge and the field is damped. The prepared source keeps
its concrete plan through the cut enlargement, and the endpoint pullbacks
feed the boundary reduction.
Source: 08-mixed.tex:3–65; 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Keep the prepared source through the enlarged damped cut and read the
forward plans from the library of its actual middle call.
Source: 08-mixed.tex:3–65; 10-terminal.tex:973–1029. -/
theorem mixed_damped_state_middle_room_forwardPlan {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) {sequence : ℕ → Space a} {limit : Space a}
    (V : MixedDampedPreparedSource C sequence limit)
    (source : PrimitiveLibraryForwardPlanSources V.source.library)
    (hdamp : S.damped = true) (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (ratio : (∃ r : ℝ, 0 ≤ r ∧ Tendsto
      (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 r)) ∨
      Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop atTop) :
    ∃ V' : MixedDampedPreparedSource C sequence limit,
      MixedDampedCutStateMargins C V' ∧ V'.MiddleCallRoom ∧
      PrimitiveLibraryForwardPlanSources V'.middleCall.primitive.library := by
  obtain ⟨V', sameSource, _, margins⟩ := mixed_damped_prepared_source_state_cut C V hdamp working
    admitted largeL largeW ratio
  have data := mixed_both_large_original_ratio_data C sequence admitted largeL largeW ratio
  refine ⟨V', margins, mixed_damped_actual_middle_call_room V' margins admitted data, ?_⟩
  change PrimitiveLibraryForwardPlanSources V'.source.library
  rw [sameSource]
  exact source

/-- Select the prepared library and retain its forward plans on the actual
middle call after enlarging the cut. Source: 10-terminal.tex:973–1029. -/
theorem mixed_damped_original_middle_room_forwardPlan {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (hdamp : S.damped = true)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto
      (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n)) atTop (𝓝 limit))
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (ratio : (∃ r : ℝ, 0 ≤ r ∧ Tendsto
      (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 r)) ∨
      Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop atTop) :
    ∃ V : MixedDampedPreparedSource C sequence limit,
      MixedDampedCutStateMargins C V ∧ V.MiddleCallRoom ∧
      PrimitiveLibraryForwardPlanSources V.middleCall.primitive.library := by
  obtain ⟨V, source⟩ :=
    mixed_damped_original_prepared_source_forwardPlan C hdamp sequence admitted limit converges
      largeL largeW ratio
  exact mixed_damped_state_middle_room_forwardPlan C V source hdamp working admitted largeL largeW
    ratio

private theorem mixed_damped_both_large_forward_plan_with_middle {a : ℕ} (P : AdmittedPrimitive a)
    {S : MixedSpec} (C : MixedCertificate P.kernel S) (model : P.model = .mixed S C)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ P.kernel.domain) (ordinaryLimit : Space a)
    (ordinaryConverges : Tendsto (fun n => P.model.withoutClocks (sequence n)) atTop
      (𝓝 ordinaryLimit))
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (ratioLimit : (∃ r : ℝ, 0 ≤ r ∧ Tendsto
        (fun n => P.model.clock 1 (sequence n) / P.model.clock 0 (sequence n)) atTop (𝓝 r)) ∨
      Tendsto (fun n => P.model.clock 1 (sequence n) / P.model.clock 0 (sequence n)) atTop atTop)
    (hdamp : S.damped = true) (words : Finset (List (Fin a))) (hzero : [] ∈ words) :
    ∃ R : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryForwardPlanSources (R.rewriting.call j).primitive.library) ∧
      (∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R))) ∧
      ∃ j, PrimitiveLibraryForwardPlanSources (R.rewriting.call j).primitive.library := by
  have hord : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n))
      atTop (𝓝 ordinaryLimit) := by simpa [model] using ordinaryConverges
  have hratio : (∃ r : ℝ, 0 ≤ r ∧ Tendsto
        (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 r)) ∨
      Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop atTop := by
    simpa [model, PrimitiveCertificate.clock] using ratioLimit
  obtain ⟨V', margins, middle, selectedSource⟩ :=
    mixed_damped_original_middle_room_forwardPlan C hdamp working sequence admitted ordinaryLimit
      hord largeL largeW hratio
  have pullbacks := mixed_damped_actual_endpoint_pullbacks V' margins admitted middle
  obtain ⟨B, forward, regimes, middleForward⟩ :=
    mixed_damped_boundary_from_endpoints_forwardPlan P C model working V' selectedSource
      pullbacks words hzero
  exact ⟨B, forward, regimes, middleForward selectedSource⟩

theorem mixed_damped_both_large_forwardPlan_reduction {a : ℕ} (P : AdmittedPrimitive a)
    {S : MixedSpec} (C : MixedCertificate P.kernel S) (model : P.model = .mixed S C)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ P.kernel.domain) (ordinaryLimit : Space a)
    (ordinaryConverges : Tendsto (fun n => P.model.withoutClocks (sequence n)) atTop
      (𝓝 ordinaryLimit))
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (ratioLimit : (∃ r : ℝ, 0 ≤ r ∧ Tendsto
        (fun n => P.model.clock 1 (sequence n) / P.model.clock 0 (sequence n)) atTop (𝓝 r)) ∨
      Tendsto (fun n => P.model.clock 1 (sequence n) / P.model.clock 0 (sequence n)) atTop atTop)
    (hdamp : S.damped = true) (words : Finset (List (Fin a))) (hzero : [] ∈ words) :
    ∃ R : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryForwardPlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨B, forward, regimes, _⟩ :=
    mixed_damped_both_large_forward_plan_with_middle P C model working sequence admitted
      ordinaryLimit ordinaryConverges largeL largeW ratioLimit hdamp words hzero
  exact ⟨B, forward, regimes⟩

theorem mixed_damped_both_large_reduction_with_forward_middle {a : ℕ} (P : AdmittedPrimitive a)
    {S : MixedSpec} (C : MixedCertificate P.kernel S) (model : P.model = .mixed S C)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ P.kernel.domain) (ordinaryLimit : Space a)
    (ordinaryConverges : Tendsto (fun n => P.model.withoutClocks (sequence n)) atTop
      (𝓝 ordinaryLimit))
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (ratioLimit : (∃ r : ℝ, 0 ≤ r ∧ Tendsto
        (fun n => P.model.clock 1 (sequence n) / P.model.clock 0 (sequence n)) atTop (𝓝 r)) ∨
      Tendsto (fun n => P.model.clock 1 (sequence n) / P.model.clock 0 (sequence n)) atTop atTop)
    (hdamp : S.damped = true) (words : Finset (List (Fin a))) (hzero : [] ∈ words) :
    ∃ R : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      (∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R))) ∧
      ∃ j, PrimitiveLibraryForwardPlanSources (R.rewriting.call j).primitive.library := by
  obtain ⟨B, forward, regimes, middle⟩ :=
    mixed_damped_both_large_forward_plan_with_middle P C model working sequence admitted
      ordinaryLimit ordinaryConverges largeL largeW ratioLimit hdamp words hzero
  exact ⟨B, fun j => (forward j).concretePlans, regimes, middle⟩

theorem mixed_damped_both_large_concrete_reduction {a : ℕ} (P : AdmittedPrimitive a)
    {S : MixedSpec} (C : MixedCertificate P.kernel S) (model : P.model = .mixed S C)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ P.kernel.domain) (ordinaryLimit : Space a)
    (ordinaryConverges : Tendsto (fun n => P.model.withoutClocks (sequence n)) atTop
      (𝓝 ordinaryLimit))
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (ratioLimit : (∃ r : ℝ, 0 ≤ r ∧ Tendsto
        (fun n => P.model.clock 1 (sequence n) / P.model.clock 0 (sequence n)) atTop (𝓝 r)) ∨
      Tendsto (fun n => P.model.clock 1 (sequence n) / P.model.clock 0 (sequence n)) atTop atTop)
    (hdamp : S.damped = true) (words : Finset (List (Fin a))) (hzero : [] ∈ words) :
    ∃ R : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨B, concrete, regimes, _⟩ :=
    mixed_damped_both_large_reduction_with_forward_middle P C model working sequence admitted
      ordinaryLimit ordinaryConverges largeL largeW ratioLimit hdamp words hzero
  exact ⟨B, concrete, regimes⟩

#print axioms mixed_damped_state_middle_room_forwardPlan
#print axioms mixed_damped_original_middle_room_forwardPlan

#print axioms mixed_damped_both_large_reduction_with_forward_middle
#print axioms mixed_damped_both_large_forwardPlan_reduction

end Hilbert16.RawPackets
