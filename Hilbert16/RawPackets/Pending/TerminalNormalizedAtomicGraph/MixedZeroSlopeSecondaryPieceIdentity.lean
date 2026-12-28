import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryPieceOperations
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryPieces
/-! # Ordinary bounded strip values are the original nested endpoint states -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates}

/-- Uniqueness identifies an ordinary operation with the actual bounded
nested path without admission to the old smaller endpoint input box.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789. -/
theorem MixedFiniteFlowOperation.secondaryPiece_identity
    (F : MixedFiniteFlowOperation C) (D : MixedZeroSlopeEndpointData U)
    (A : ℝ) (hA : 0 ≤ A) (n : ℕ) (outer inner : Bool)
    (hcut : 2*A ≤ D.endpointClock n outer)
    (harg : D.secondaryPieceArguments A n outer inner ∈
      ball F.operation.center (2*F.operation.radius)) :
    F.operation.value (D.secondaryPieceArguments A n outer inner) =
      K.solution (D.originalPoint n) (D.secondaryPieceTime A n outer inner 1) := by
  obtain ⟨z,hz,hd,hroom,hvalue⟩ := F.solves _ harg
  have hold (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    (D.secondaryPiece_path A hA n outer inner hcut t ht).2.1
  have hinit : z 0 = D.secondaryPieceState A n outer inner 0 :=
    hz.trans (D.secondaryPiece_initial A n outer inner).symm
  have heq := Hilbert16.Flows.eqOn_Icc_of_analytic_right
    (Hilbert16.Flows.analyticOnNhd_slice (mixedFiniteField_analytic S)
      (C.layout (D.secondaryPieceArguments A n outer inner)))
    (HasDerivAt.continuousOn hd) hroom
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (HasDerivAt.continuousOn hold)
    (fun t ht => (hold t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hinit
  have h := heq (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  change z 1 = K.solution (D.originalPoint n) (D.secondaryPieceTime A n outer inner 1)-S.stateCenter at h
  linarith only [h,hvalue]

end Hilbert16.RawPackets
