import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFiniteArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFiniteOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFiniteParameters
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointLargeCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointOrdinaryResidualArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieceControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAEndpointComplete
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalModels.StableCoordinates
/-! # Concrete residual plans on the large endpoint pieces

A finite piece is an ordinary operation. A large piece is the same residual
source, and that source keeps its concrete plan beside the piece.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778,838–871;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable (planSource : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀},
      RetestablePrimitiveLibrary model → Prop)

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}

theorem additiveA_endpoint_pieces_with_sources (C : AdditiveACertificate K S) (A : ℝ)
    (sequence : ℕ → Space a)
    (sources : ∃ p : Bool → AdditiveAEndpointTuple S, ∀ right : Bool,
      |(p right).1| < 1 / 4 ∧ 0 ≤ (p right).2.2.2.2 ∧
      ‖(p right).2.2.2.1 - S.parameterCenter‖ < S.parameterRadius ∧
      |(p right).2.2.1| < S.stateRadius ∧
      Tendsto (fun n => additiveAEndpointTuple C A right (sequence n)) atTop (𝓝 (p right)) ∧
      Tendsto (fun n => additiveAEndpointTupleSlow (additiveAEndpointTuple C A right (sequence n)))
        atTop (𝓝 (additiveAEndpointTupleSlow (p right))) ∧
      Tendsto (fun n => additiveAEndpointActionState C A right (sequence n) 0) atTop
        (𝓝 (p right).2.2.1) ∧
      ∃ b : AdditiveAActionStableField S (additiveAEndpointTupleSlow (p right)),
        ∃ B : StableResidualField b.spec (additiveAEndpointTupleSlow (p right)),
          ∃ Q : StableResidualSource B, planSource Q.library ∧
            (AdditiveAEndpointFiniteControls C A right sequence (p right) ∨
              AdditiveAEndpointLargeControls C A right sequence (p right) b B Q)) :
    ∃ P : Bool → AdditiveAEndpointPiece S,
      (∀ right, (P right).Realizes C A right sequence) ∧
      ∀ right, match P right with
        | .finite _ => True
        | .large _ _ _ Q _ _ => planSource Q.library := by
  obtain ⟨p, hp⟩ := sources
  have h (right : Bool) : ∃ P : AdditiveAEndpointPiece S,
      P.Realizes C A right sequence ∧
        match P with
        | .finite _ => True
        | .large _ _ _ Q _ _ => planSource Q.library := by
    obtain ⟨_, _, _, _, _, _, _, b, B, Q, hQ, alternatives⟩ := hp right
    rcases alternatives with hf | hl
    · obtain ⟨T, hT, hlimit, op, hcenter, hvalue, hargs, hid, houtput, htail⟩ := hf
      refine ⟨.finite op, ⟨⟨hargs, hvalue, houtput⟩, ?_, ?_⟩, trivial⟩
      · intro x hx harg
        exact hid x hx harg.2
      · exact htail
    · obtain ⟨D, hD, op, hcenter, hvalue, hfast, hargs, room, hopen, ha, hid, hflow, htail⟩ := hl
      refine ⟨.large _ b B Q D op, ⟨⟨hD, hargs, room⟩, ?_, ?_⟩, hQ⟩
      · intro x hx harg
        exact hid x harg
      · exact htail
  choose P hP using h
  exact ⟨P, fun right => (hP right).1, fun right => (hP right).2⟩

theorem additiveA_endpoint_concrete_pieces :
    type_of% (@additiveA_endpoint_pieces_with_sources (fun L => PrimitiveLibraryConcretePlanSources L)) :=
  @additiveA_endpoint_pieces_with_sources (fun L => PrimitiveLibraryConcretePlanSources L)

theorem additiveA_endpoint_forward_pieces :
    type_of% (@additiveA_endpoint_pieces_with_sources (fun L => PrimitiveLibraryForwardPlanSources L)) :=
  @additiveA_endpoint_pieces_with_sources (fun L => PrimitiveLibraryForwardPlanSources L)

end Hilbert16.RawPackets
