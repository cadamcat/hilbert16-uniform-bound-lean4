import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The actual undamped source and ordinary endpoints give an open composition -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}

def MixedUndampedPreparedSource.OrdinaryFullComposition
    (U : MixedUndampedPreparedSource C V limit r rates) : Prop :=
  ∃ Q : MixedAuxiliaryRegimeSelection C (sequence ∘ V.subsequence),
    ∃ room : LargeTerminalCallRoom U.middleCall
      (fun n => mixedUndampedMiddleAnchor C U.cut Q.swapped (sequence (V.subsequence (Q.subsequence n)))),
    ∃ F : Bool → MixedFiniteFlowOperation C,
      (∀ left, Tendsto (fun n => mixedUndampedEndpointArguments C U.cut left
        (sequence (V.subsequence (Q.subsequence n)))) atTop (𝓝 (F left).operation.center)) ∧
      Tendsto (fun n => mixedUndampedLeftArguments C U.cut (sequence (V.subsequence (Q.subsequence n))))
        atTop (𝓝 (F true).operation.center) ∧
      Tendsto (fun n => mixedUndampedRightArguments C U (F true).operation
        (sequence (V.subsequence (Q.subsequence n)))) atTop (𝓝 (F false).operation.center) ∧
      IsOpen (mixedUndampedCompositeDomain C U (fun left => (F left).operation)) ∧
      AnalyticOnNhd ℝ (mixedUndampedCompositeTransfer C U (fun left => (F left).operation))
        (mixedUndampedCompositeDomain C U (fun left => (F left).operation)) ∧
      (∀ x ∈ mixedUndampedCompositeDomain C U (fun left => (F left).operation),
        mixedUndampedCompositeArguments (S := S) C U.cut (F true).operation x =
          mixedUndampedMiddleArguments (S := S) C U.cut x ∧
        mixedUndampedRightArguments C U (F true).operation x = mixedUndampedEndpointArguments C U.cut false x ∧
        mixedUndampedCompositeTransfer C U (fun left => (F left).operation) x = K.transfer x) ∧
      (∀ word x, x ∈ mixedUndampedCompositeDomain C U (fun left => (F left).operation) →
        independentJet word (mixedUndampedCompositeTransfer C U (fun left => (F left).operation)) x =
          independentJet word K.transfer x) ∧
      ∀ n, sequence (V.subsequence (Q.subsequence n)) ∈
        mixedUndampedCompositeDomain C U (fun left => (F left).operation)

/-- One common actual endpoint selection supplies the open sequential
formula, its original transfer identity and every old independent jet.
The source, library, cut and independent middle room are unchanged.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_undamped_actual_ordinary_composition
    (U : MixedUndampedPreparedSource C V limit r rates)
    (whole : U.WholeMiddle) (endpoints : U.FiniteEndpointOperations) :
    U.OrdinaryFullComposition := by
  obtain ⟨Q,room,F,hconv,tail⟩ := endpoints
  have admitted (n : ℕ) : sequence (V.subsequence (Q.subsequence n)) ∈
      mixedUndampedCompositeDomain C U (fun left => (F left).operation) :=
    mixed_undamped_composition_domain_admitted C U F whole
      ⟨Q.admitted n,(tail n).1⟩ (tail n).2.1 (fun left => ((tail n).2.2 left).1)
  have hleft : (fun n => mixedUndampedEndpointArguments C U.cut true
      (sequence (V.subsequence (Q.subsequence n)))) =
      (fun n => mixedUndampedLeftArguments C U.cut (sequence (V.subsequence (Q.subsequence n)))) := by
    funext n
    exact (mixedUndampedLeftArguments_original C U (Q.admitted n)).symm
  have hright : (fun n => mixedUndampedEndpointArguments C U.cut false
      (sequence (V.subsequence (Q.subsequence n)))) =
      (fun n => mixedUndampedRightArguments C U (F true).operation
        (sequence (V.subsequence (Q.subsequence n)))) := by
    funext n
    exact (mixed_undamped_composition_domain_original C U F whole (admitted n)).2.1.symm
  refine ⟨Q,room,F,hconv,?_,?_,mixedUndampedCompositeDomain_open C U _,
    (mixed_undamped_composition_analytic C U _).2.2.2.2,
    fun _ hx => mixed_undamped_composition_domain_original C U F whole hx,
    fun word _ hx => mixed_undamped_composition_old_jets C U F whole word hx,admitted⟩
  · rw [← hleft]
    exact hconv true
  · rw [← hright]
    exact hconv false

end Hilbert16.RawPackets
