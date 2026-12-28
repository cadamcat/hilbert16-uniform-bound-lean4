import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointActionControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieceControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleEndpointCompleteSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
/-! # Full transfer composition with independent endpoint inputs -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

def additiveAFirstEndpoint (S : AdditiveASpec) : Bool := if S.sign = -1 then false else true

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

theorem additiveAEndpointActionState_ordered (A : ℝ) (hA : 1 < A)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    additiveAEndpointActionState C A (additiveAFirstEndpoint S) x 0 = K.input x ∧
    additiveAEndpointActionState C A (additiveAFirstEndpoint S) x 1 = additiveAMiddleInput C A x ∧
    additiveAEndpointActionState C A (!additiveAFirstEndpoint S) x 0 = additiveAMiddleOutput C A x ∧
    additiveAEndpointActionState C A (!additiveAFirstEndpoint S) x 1 = K.transfer x := by
  have hl := additiveAEndpointActionState_endpoints C A hA false hx
  have hr := additiveAEndpointActionState_endpoints C A hA true hx
  rcases S.sign_choice with h | h <;>
    simp only [additiveAFirstEndpoint, h, show (1 : ℝ) ≠ -1 by norm_num,
      ite_true, ite_false, Bool.false_eq_true, Bool.not_false, Bool.not_true] at * <;> tauto

def additiveAComposedEntry (A : ℝ) (P : Bool → AdditiveAEndpointPiece S) (x : Space a) : ℝ :=
  (P (additiveAFirstEndpoint S)).value C A (additiveAFirstEndpoint S) (x, K.input x)

variable {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))

def additiveAComposedMiddleArguments (A : ℝ) (P : Bool → AdditiveAEndpointPiece S) (x : Space a) :=
  additiveAMiddleArguments C Q A x (additiveAComposedEntry C A P x)

def additiveAComposedMiddle (A : ℝ) (P : Bool → AdditiveAEndpointPiece S) (x : Space a) : ℝ :=
  Q.room.kernel.transfer (additiveAComposedMiddleArguments C Q A P x)

def additiveAComposedTransfer (A : ℝ) (P : Bool → AdditiveAEndpointPiece S) (x : Space a) : ℝ :=
  (P (!additiveAFirstEndpoint S)).value C A (!additiveAFirstEndpoint S)
    (x, additiveAComposedMiddle C Q A P x)

def additiveACompositionDomain (A : ℝ) (P : Bool → AdditiveAEndpointPiece S) : Set (Space a) :=
  additiveAMiddleCommonDomain C Q A ∩
    ((fun x => (x, additiveAEndpointActionState C A false x 0)) ⁻¹' (P false).domain C A false ∩
      (fun x => (x, additiveAEndpointActionState C A true x 0)) ⁻¹' (P true).domain C A true)

theorem additiveACompositionDomain_endpoint (A : ℝ) (P : Bool → AdditiveAEndpointPiece S)
    {x : Space a} (hx : x ∈ additiveACompositionDomain C Q A P) (right : Bool) :
    (x, additiveAEndpointActionState C A right x 0) ∈ (P right).domain C A right := by
  cases right
  · exact hx.2.1
  · exact hx.2.2

/-- Each old independent argument on the common open domain satisfies the
actual endpoint-middle-endpoint composition. The order follows the sign,
and the output of each piece is the next piece's independent input.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem additiveA_full_composition (A : ℝ) (hA : 1 < A) (P : Bool → AdditiveAEndpointPiece S)
    (sequence : ℕ → Space a) (hP : ∀ right, (P right).Realizes C A right sequence)
    {x : Space a} (hx : x ∈ additiveACompositionDomain C Q A P) :
    additiveAComposedEntry C A P x = additiveAMiddleInput C A x ∧
      additiveAComposedMiddleArguments C Q A P x =
        additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x) ∧
      additiveAComposedMiddle C Q A P x = additiveAMiddleOutput C A x ∧
      additiveAComposedTransfer C Q A P x = K.transfer x := by
  have hb := additiveAEndpointActionState_ordered C A hA hx.1.1
  have hi : additiveAComposedEntry C A P x = additiveAMiddleInput C A x := by
    unfold additiveAComposedEntry
    rw [← hb.1]
    exact ((hP _).2.1 x hx.1.1 (additiveACompositionDomain_endpoint C Q A P hx _)).trans hb.2.1
  have ha : additiveAComposedMiddleArguments C Q A P x =
      additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x) := by
    unfold additiveAComposedMiddleArguments
    rw [hi]
  have hm : additiveAComposedMiddle C Q A P x = additiveAMiddleOutput C A x := by
    unfold additiveAComposedMiddle
    rw [ha]
    exact additiveA_middle_open_transfer_identity C Q A hA x hx.1
  refine ⟨hi, ha, hm, ?_⟩
  unfold additiveAComposedTransfer
  rw [hm, ← hb.2.2.1]
  exact ((hP _).2.1 x hx.1.1 (additiveACompositionDomain_endpoint C Q A P hx _)).trans hb.2.2.2

end Hilbert16.RawPackets
