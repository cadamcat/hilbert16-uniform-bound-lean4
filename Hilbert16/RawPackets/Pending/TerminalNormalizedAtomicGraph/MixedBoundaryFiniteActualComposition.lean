import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteActualEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteCompositionIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteWholeMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerEndpointOperations
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The actual shifted source and both ordinary endpoints give one full composition -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryFiniteSource D limit}

namespace MixedBoundaryFiniteCall

def FullComposition (B : MixedBoundaryFiniteCall F) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ O : Bool → MixedFiniteFlowOperation D.referenceCertificate,
    (∀ left,
      (D.referenceCertificate.layout (O left).operation.center).1 = B.cut*(F.normalization.scale : ℝ) ∧
      (D.referenceCertificate.layout (O left).operation.center).2.1 = 0 ∧
      Tendsto (fun n => F.actualEndpointArguments B.cut left
        (sequence (F.index (B.subsequence (σ n))))) atTop (𝓝 (O left).operation.center) ∧
      (∀ x ∈ K.domain, F.shift B.cut x ∈ Icc (0 : ℝ) 1 →
        F.actualEndpointArguments B.cut left x ∈ ball (O left).operation.center (2*(O left).operation.radius) →
        (O left).operation.value (F.actualEndpointArguments B.cut left x) =
          K.solution x (mixedEndpointTime (F.shift B.cut x) left 1)) ∧
      Tendsto (fun n => K.solution (sequence (F.index (B.subsequence (σ n))))
        (mixedEndpointTime (F.shift B.cut (sequence (F.index (B.subsequence (σ n))))) left 1))
        atTop (𝓝 ((O left).operation.value (O left).operation.center))) ∧
    Tendsto (fun n => F.firstArguments B.cut (sequence (F.index (B.subsequence (σ n)))))
      atTop (𝓝 (O true).operation.center) ∧
    Tendsto (fun n => F.lastArguments B.cut O (sequence (F.index (B.subsequence (σ n)))))
      atTop (𝓝 (O false).operation.center) ∧
    Nonempty (LargeTerminalCallRoom F.source.call
      (fun n => F.arguments B.cut (sequence (F.index (B.subsequence (σ n)))))) ∧
    IsOpen (F.seriesDomain B.cut O) ∧
    AnalyticOnNhd ℝ (F.seriesTransfer B.cut O) (F.seriesDomain B.cut O) ∧
    (∀ x ∈ F.seriesDomain B.cut O,
      F.seriesArguments B.cut O x = F.arguments B.cut x ∧
      F.seriesMiddle B.cut O x = K.solution x (1-F.shift B.cut x) ∧
      F.lastArguments B.cut O x = F.actualEndpointArguments B.cut false x ∧
      F.seriesTransfer B.cut O x = K.transfer x) ∧
    (∀ word x, x ∈ F.seriesDomain B.cut O →
      independentJet word (F.seriesTransfer B.cut O) x = independentJet word K.transfer x) ∧
    ∀ n, sequence (F.index (B.subsequence (σ n))) ∈ F.seriesDomain B.cut O ∧
      sequence (F.index (B.subsequence (σ n))) ∈ F.commonDomain B.cut ∧
      ∀ left, F.actualEndpointArguments B.cut left (sequence (F.index (B.subsequence (σ n)))) ∈
        ball (O left).operation.center (O left).operation.radius

end MixedBoundaryFiniteCall

/-- The actual endpoint construction supplies one open full old-argument
composition and EVERY old independent jet identity. The same source,
cut, library, independent chamber and endpoint operations are retained.
Source: 10-terminal.tex:846–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_boundary_finite_actual_full_composition (B : MixedBoundaryFiniteCall F)
    (endpoints : B.EndpointOperations) : B.FullComposition := by
  obtain ⟨σ,hσ,O,hop,hroom,htail⟩ := endpoints
  have hevent : ∀ᶠ n in atTop,
      sequence (F.index (B.subsequence (σ n))) ∈ F.seriesDomain B.cut O ∧
      sequence (F.index (B.subsequence (σ n))) ∈ F.commonDomain B.cut ∧
      ∀ left, F.actualEndpointArguments B.cut left (sequence (F.index (B.subsequence (σ n)))) ∈
        ball (O left).operation.center (O left).operation.radius := by
    filter_upwards [htail] with n hn
    exact ⟨F.series_domain_admitted B.cut B.cut_positive.le O hn.1.1.1 hn.1.1.2 hn.1.2 hn.2,hn⟩
  obtain ⟨start,hstart⟩ := eventually_atTop.mp hevent
  let τ := fun n => σ (n+start)
  have member (n : ℕ) := hstart (n+start) (by omega)
  have ht := tendsto_add_atTop_nat start
  refine ⟨τ,fun _ _ h => hσ (Nat.add_lt_add_right h start),O,?_,?_,?_,?_,
    F.seriesDomain_open B.cut O,F.seriesTransfer_analytic B.cut O,?_,?_,member⟩
  · intro left
    exact ⟨(hop left).1,(hop left).2.1,(hop left).2.2.1.comp ht,
      (hop left).2.2.2.1,(hop left).2.2.2.2.comp ht⟩
  · apply ((hop true).2.2.1.comp ht).congr'
    exact Eventually.of_forall fun n => (F.firstArguments_actual B.cut (member n).1.1).symm
  · apply ((hop false).2.2.1.comp ht).congr'
    exact Eventually.of_forall fun n => (F.series_path B.cut B.cut_positive.le O (member n).1).2.2.symm
  · exact hroom.map fun room => mixedIntegerCallRoomSubsequence F.source
      (fun n => F.arguments B.cut (sequence (F.index (B.subsequence (σ n))))) room
        (fun n => n+start) ht
  · intro x hx
    obtain ⟨ha,hm,hr⟩ := F.series_path B.cut B.cut_positive.le O hx
    exact ⟨ha,hm,hr,F.series_identity B.cut B.cut_positive.le O hx⟩
  · intro word x hx
    exact F.series_old_jets B.cut B.cut_positive.le O word hx

end Hilbert16.RawPackets
