import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryFlow
/-! # Four bounded strips on the original nested endpoint paths -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates}

def MixedZeroSlopeEndpointData.secondaryPieceTime (D : MixedZeroSlopeEndpointData U)
    (A : ℝ) (n : ℕ) (outer inner : Bool) (s : ℝ) : ℝ :=
  mixedEndpointTime (mixedReciprocalCut U.cut (C.layout (D.originalPoint n)).1
    (C.layout (D.originalPoint n)).2.1) outer
      (mixedEndpointTime (A/D.endpointClock n outer) inner s)

def MixedZeroSlopeEndpointData.secondaryPieceState (D : MixedZeroSlopeEndpointData U)
    (A : ℝ) (n : ℕ) (outer inner : Bool) (s : ℝ) : ℝ :=
  K.solution (D.originalPoint n) (D.secondaryPieceTime A n outer inner s)-S.stateCenter

/-- Each actual bounded strip retains every independent endpoint
coefficient and uses its original path's actual incoming state.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789. -/
def MixedZeroSlopeEndpointData.secondaryPieceArguments (D : MixedZeroSlopeEndpointData U)
    (A : ℝ) (n : ℕ) (outer inner : Bool) : Space a :=
  mixedEndpointArguments C (A/D.endpointClock n outer) inner (D.endpointPoint n outer)
    (K.solution (D.originalPoint n) (D.secondaryPieceTime A n outer inner 0))

theorem MixedZeroSlopeEndpointData.secondaryPiece_initial (D : MixedZeroSlopeEndpointData U)
    (A : ℝ) (n : ℕ) (outer inner : Bool) :
    D.secondaryPieceState A n outer inner 0 =
      (C.layout (D.secondaryPieceArguments A n outer inner)).2.2.2.2.1-S.stateCenter := by
  rw [secondaryPieceArguments,mixedEndpointArguments_layout]
  rfl

/-- Double affine restriction gives the exact independent finite field
and the same retained working-state margin for all four bounded pieces.
Neither reanchored endpoint is required to be an old admitted input.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789. -/
theorem MixedZeroSlopeEndpointData.secondaryPiece_path (D : MixedZeroSlopeEndpointData U)
    (A : ℝ) (hA : 0 ≤ A) (n : ℕ) (outer inner : Bool)
    (hcut : 2*A ≤ D.endpointClock n outer) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    |D.secondaryPieceState A n outer inner s| ≤ D.bound ∧
    HasDerivAt (D.secondaryPieceState A n outer inner)
      (mixedFiniteField S (C.layout (D.secondaryPieceArguments A n outer inner),s,
        D.secondaryPieceState A n outer inner s)) s ∧
    (C.layout (D.secondaryPieceArguments A n outer inner),s,
      D.secondaryPieceState A n outer inner s) ∈ mixedFiniteDomain S := by
  have hδ := layerMiddleShift_mem hA (D.endpointClock_positive n outer) hcut
  have ht := mixedEndpointTime_mem (A/D.endpointClock n outer) inner
    ⟨hδ.1,hδ.2.trans (by norm_num)⟩ s hs
  have hp := D.paths n outer _ ht
  refine ⟨hp.1,?_,?_⟩
  · have hd := hp.2.1.comp s (mixedEndpointTime_derivative (A/D.endpointClock n outer) inner s)
    change HasDerivAt _ (mixedFiniteField S
      (C.layout (mixedEndpointArguments C _ _ _ _),s,_)) s
    rw [mixedEndpointArguments_layout,mixedFiniteEndpoint_field]
    simpa only [Function.comp_def,mul_comm] using! hd
  · change complexify (mixedFiniteArgument S (C.layout (mixedEndpointArguments C _ _ _ _),s,_)) ∈ S.field.domain
    rw [mixedEndpointArguments_layout,mixedFiniteEndpoint_argument]
    exact hp.2.2

theorem MixedZeroSlopeEndpointData.secondaryPiece_box (D : MixedZeroSlopeEndpointData U)
    (A : ℝ) (hA : 0 ≤ A) (n : ℕ) (outer inner : Bool)
    (hcut : 2*A ≤ D.endpointClock n outer) (M N : ℝ)
    (hL : (C.layout (D.endpointPoint n outer)).1*(A/D.endpointClock n outer) ≤ M)
    (hW : (C.layout (D.endpointPoint n outer)).2.1*(A/D.endpointClock n outer) ≤ N) :
    C.layout (D.secondaryPieceArguments A n outer inner) ∈
      mixedFiniteParameterBox S M N C.amplitude D.bound C.parameterSlack := by
  rw [secondaryPieceArguments,mixedEndpointArguments_layout]
  have hδ := layerMiddleShift_mem hA (D.endpointClock_positive n outer) hcut
  exact mixedFiniteEndpointParameters_box (D.endpoint_box n outer) _
    ⟨hδ.1,hδ.2.trans (by norm_num)⟩ inner _ M N
    (D.secondaryPiece_path A hA n outer inner hcut 0 (by norm_num)).1 hL hW

end Hilbert16.RawPackets
