import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointCompleteSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFiniteArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFiniteOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFiniteParameters
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointLargeCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointOrdinaryResidualArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalModels.StableCoordinates
/-! # The actual endpoint sources construct the independent input pieces -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}

def AdditiveAEndpointPiece.normalized (P : AdditiveAEndpointPiece S) (C : AdditiveACertificate K S)
    (A : ℝ) (right : Bool) (sequence : ℕ → Space a) : Prop :=
  match P with
  | .finite op =>
      Tendsto (fun n => additiveAEndpointFiniteArguments C A right (sequence n)) atTop (𝓝 op.center) ∧
      |op.value op.center| < S.stateRadius ∧
      Tendsto (fun n => additiveAEndpointActionState C A right (sequence n) 1) atTop (𝓝 (op.value op.center))
  | .large _ _ _ Q D op => 0 < D ∧
      Tendsto (fun n => additiveAEndpointFastArguments C A right (sequence n)) atTop (𝓝 op.center) ∧
      Nonempty (LargeTerminalCallRoom Q.call
        (fun n => additiveAEndpointOrdinaryResidualArguments C A right D op (sequence n)))

def AdditiveAEndpointPiece.Realizes (P : AdditiveAEndpointPiece S) (C : AdditiveACertificate K S)
    (A : ℝ) (right : Bool) (sequence : ℕ → Space a) : Prop :=
  P.normalized C A right sequence ∧
    (∀ x ∈ additiveAMiddleCutDomain C A,
      (x, additiveAEndpointActionState C A right x 0) ∈ P.domain C A right →
      P.value C A right (x, additiveAEndpointActionState C A right x 0) =
        additiveAEndpointActionState C A right x 1) ∧
    ∀ᶠ n in atTop, (sequence n, additiveAEndpointActionState C A right (sequence n) 0) ∈ P.domain C A right

/-- BOTH actual endpoint alternatives produce explicit formulas with an
independent scalar input. Their old boundary identities hold on open
domains containing an actual tail; their original normalized calls retain
the same source libraries and independent chambers.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778,838–871. -/
theorem additiveA_endpoint_pieces (C : AdditiveACertificate K S) (A : ℝ)
    (sequence : ℕ → Space a) (sources : AdditiveAEndpointCompleteSourcesAt C A sequence) :
    ∃ P : Bool → AdditiveAEndpointPiece S, ∀ right, (P right).Realizes C A right sequence := by
  obtain ⟨p, hp⟩ := sources
  have h (right : Bool) : ∃ P : AdditiveAEndpointPiece S, P.Realizes C A right sequence := by
    obtain ⟨_, _, _, _, _, _, _, b, B, Q, alternatives⟩ := hp right
    rcases alternatives with hf | hl
    · obtain ⟨T, hT, hlimit, op, hcenter, hvalue, hargs, hid, houtput, htail⟩ := hf
      refine ⟨.finite op, ⟨hargs, hvalue, houtput⟩, ?_, ?_⟩
      · intro x hx harg
        exact hid x hx harg.2
      · exact htail
    · obtain ⟨D, hD, op, hcenter, hvalue, hfast, hargs, room, hopen, ha, hid, hflow, htail⟩ := hl
      refine ⟨.large _ b B Q D op, ⟨hD, hargs, room⟩, ?_, ?_⟩
      · intro x hx harg
        exact hid x harg
      · exact htail
  choose P hP using h
  exact ⟨P, hP⟩

end Hilbert16.RawPackets
