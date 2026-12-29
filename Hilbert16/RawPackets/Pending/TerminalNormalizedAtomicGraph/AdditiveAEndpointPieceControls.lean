import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
/-! # The actual endpoint sources construct the independent input pieces -/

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

end Hilbert16.RawPackets
