import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedActualCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedStateSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointOriginalFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
/-! # Both actual damped endpoints enter the original mixed kernel -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {limit : Space a}

/-- The first endpoint keeps the original admitted input. The last
uses the actual old cut state, whose strict old-input margin was proved
before choosing any endpoint reduction.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_damped_endpoint_arguments_admitted
    (V : MixedDampedPreparedSource C sequence limit)
    (margins : MixedDampedCutStateMargins C V) (admitted : ∀ n, sequence n ∈ K.domain) :
    ∀ᶠ n in atTop, ∀ left : Bool, mixedDampedEndpointArguments C V.cut left (sequence n) ∈ K.domain := by
  filter_upwards [margins] with n hn
  intro left
  let x := sequence n
  let δ := mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1
  obtain ⟨hL,hW,_,_,_,_,_,_,_,hinput,_⟩ := (C.admitted x).mp (admitted n)
  have hδ : 0 < δ := add_pos (div_pos V.cut_positive hL) (div_pos V.cut_positive hW)
  have hδ₁ : δ ≤ 1 := by linarith only [hn.1]
  apply mixedEndpointArguments_admitted C δ left x (admitted n) hδ hδ₁
  cases left with
  | false =>
      rw [(mixedEndpointTime_endpoints δ).2.2.1,S.damped_center V.source.damped,sub_zero]
      exact hn.2.2.2.2.trans (half_lt_self C.inputRadius_positive)
  | true =>
      rw [(mixedEndpointTime_endpoints δ).1,K.solution_initial x (admitted n),C.input_identity x (admitted n)]
      exact hinput

end Hilbert16.RawPackets
