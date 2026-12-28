import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryPieceOperations
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Ordinary bounded strip values are the original nested endpoint states -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}

/-- Uniqueness identifies an ordinary operation with the actual bounded
nested path without admission to the old smaller endpoint input box.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789. -/
theorem MixedFiniteFlowOperation.boundarySecondaryPiece_identity
    (Q : MixedFiniteFlowOperation D.referenceCertificate) (T : MixedBoundaryLargeEndpointData F)
    (A : ℝ) (hA : 0 ≤ A) (n : ℕ) (outer inner : Bool)
    (hcut : 2*A ≤ T.endpointClock n outer)
    (harg : T.secondaryPieceArguments A n outer inner ∈
      ball Q.operation.center (2*Q.operation.radius)) :
    Q.operation.value (T.secondaryPieceArguments A n outer inner) =
      K.solution (T.originalPoint n) (T.secondaryPieceTime A n outer inner 1) := by
  obtain ⟨z,hz,hd,hroom,hvalue⟩ := Q.solves _ harg
  have hold (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    (T.secondaryPiece_path A hA n outer inner hcut t ht).2.1
  have hinit : z 0 = T.secondaryPieceState A n outer inner 0 :=
    hz.trans (T.secondaryPiece_initial A n outer inner).symm
  have heq := Hilbert16.Flows.eqOn_Icc_of_analytic_right
    (Hilbert16.Flows.analyticOnNhd_slice (mixedFiniteField_analytic D.spec)
      (D.referenceCertificate.layout (T.secondaryPieceArguments A n outer inner)))
    (HasDerivAt.continuousOn hd) hroom
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (HasDerivAt.continuousOn hold)
    (fun t ht => (hold t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hinit
  have h := heq (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  change z 1 = K.solution (T.originalPoint n) (T.secondaryPieceTime A n outer inner 1)-D.spec.stateCenter at h
  linarith only [h,hvalue]

end Hilbert16.RawPackets
