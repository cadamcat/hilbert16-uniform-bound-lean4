import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedClockConeLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedUndampedGlue
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedUndampedPrepared
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedZeroSlopeGlue
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Undamped both-large reduction for a positive slope

An infinite ratio cannot occur when the field is undamped. A positive
slope with no zero rate uses the interior center. A zero rate is retained
separately.
Source: 08-mixed.tex:18–39,54–65; 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem mixed_undamped_both_large_forward_reduction {a : ℕ} (P : AdmittedPrimitive a)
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
    (hdamp : S.damped = false) (words : Finset (List (Fin a))) :
    (∃ R : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryForwardPlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R))) ∨
    (∃ r : ℝ, 0 < r ∧ Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1)
        atTop (𝓝 r) ∧
      ((∃ j, S.left.rate r j = 0) ∨ ∃ j, S.right.rate r j = 0)) := by
  have hord : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n))
      atTop (𝓝 ordinaryLimit) := by simpa [model] using ordinaryConverges
  have hratio : (∃ r : ℝ, 0 ≤ r ∧ Tendsto
        (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 r)) ∨
      Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop atTop := by
    simpa [model, PrimitiveCertificate.clock] using ratioLimit
  have hfinite : ∃ r : ℝ, 0 ≤ r ∧ Tendsto
      (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 r) := by
    rcases hratio with hf | hi
    · exact hf
    · have ht := mixed_original_infinite_ratio_damped C sequence admitted hi
      rw [hdamp] at ht
      contradiction
  obtain ⟨r, hr, hlim⟩ := hfinite
  obtain ⟨V⟩ := mixed_undamped_original_interior_center C hdamp working sequence admitted largeL
  rcases mixed_undamped_actual_slope_alternative C sequence admitted r hr hlim with rates | ⟨hp, hzero⟩
  · rcases lt_or_eq_of_le hr with hp | hz
    · exact Or.inl (mixed_undamped_positive_from_interior_forwardPlan C V admitted ordinaryLimit hord largeL
        largeW r hp rates hlim hdamp working words)
    · subst hz
      obtain ⟨U, hQ⟩ := mixed_undamped_prepare_source_forwardPlan C V admitted ordinaryLimit hord
        largeL largeW 0 rates hlim
      exact Or.inl (zero_slope_boundary_from_prepared_forward U hQ admitted working hdamp words)
  · exact Or.inr ⟨r, hp, hlim, hzero⟩

theorem mixed_undamped_both_large_concrete_reduction {a : ℕ} (P : AdmittedPrimitive a)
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
    (hdamp : S.damped = false) (words : Finset (List (Fin a))) :
    (∃ R : KernelBoundaryReduction P.kernel words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R))) ∨
    (∃ r : ℝ, 0 < r ∧ Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1)
        atTop (𝓝 r) ∧
      ((∃ j, S.left.rate r j = 0) ∨ ∃ j, S.right.rate r j = 0)) := by
  rcases mixed_undamped_both_large_forward_reduction P C model working sequence admitted
      ordinaryLimit ordinaryConverges largeL largeW ratioLimit hdamp words with
    ⟨R, forward, regimes⟩ | boundary
  · exact Or.inl ⟨R, fun j => (forward j).concretePlans, regimes⟩
  · exact Or.inr boundary

#print axioms mixed_undamped_both_large_forward_reduction

end Hilbert16.RawPackets
