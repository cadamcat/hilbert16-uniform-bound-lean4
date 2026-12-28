import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliarySelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Four bounded strips on the original nested endpoint paths -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}

def MixedBoundaryLargeEndpointData.secondaryPieceTime (T : MixedBoundaryLargeEndpointData F)
    (A : ℝ) (n : ℕ) (outer inner : Bool) (s : ℝ) : ℝ :=
  mixedEndpointTime (F.shift (T.originalPoint n)) outer
      (mixedEndpointTime (A/T.endpointClock n outer) inner s)

def MixedBoundaryLargeEndpointData.secondaryPieceState (T : MixedBoundaryLargeEndpointData F)
    (A : ℝ) (n : ℕ) (outer inner : Bool) (s : ℝ) : ℝ :=
  K.solution (T.originalPoint n) (T.secondaryPieceTime A n outer inner s)-D.spec.stateCenter

/-- Each actual bounded strip retains every independent endpoint
coefficient and uses its original path's actual incoming state.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789. -/
def MixedBoundaryLargeEndpointData.secondaryPieceArguments (T : MixedBoundaryLargeEndpointData F)
    (A : ℝ) (n : ℕ) (outer inner : Bool) : MixedPoint D.spec :=
  mixedEndpointArguments D.referenceCertificate (A/T.endpointClock n outer) inner (T.endpointPoint n outer)
    (K.solution (T.originalPoint n) (T.secondaryPieceTime A n outer inner 0))

theorem MixedBoundaryLargeEndpointData.secondaryPiece_initial (T : MixedBoundaryLargeEndpointData F)
    (A : ℝ) (n : ℕ) (outer inner : Bool) :
    T.secondaryPieceState A n outer inner 0 =
      (D.referenceCertificate.layout (T.secondaryPieceArguments A n outer inner)).2.2.2.2.1-D.spec.stateCenter := by
  rw [secondaryPieceArguments,mixedEndpointArguments_layout]
  rfl

/-- Double affine restriction gives the exact independent finite field
and the same retained working-state margin for all four bounded pieces.
The numerical reference chart supplies only coordinates.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789. -/
theorem MixedBoundaryLargeEndpointData.secondaryPiece_path (T : MixedBoundaryLargeEndpointData F)
    (A : ℝ) (hA : 0 ≤ A) (n : ℕ) (outer inner : Bool)
    (hcut : 2*A ≤ T.endpointClock n outer) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    |T.secondaryPieceState A n outer inner s| ≤ T.bound ∧
    HasDerivAt (T.secondaryPieceState A n outer inner)
      (mixedFiniteField D.spec (D.referenceCertificate.layout (T.secondaryPieceArguments A n outer inner),s,
        T.secondaryPieceState A n outer inner s)) s ∧
    (D.referenceCertificate.layout (T.secondaryPieceArguments A n outer inner),s,
      T.secondaryPieceState A n outer inner s) ∈ mixedFiniteDomain D.spec := by
  have hδ := layerMiddleShift_mem hA (T.endpointClock_positive n outer) hcut
  have ht := mixedEndpointTime_mem (A/T.endpointClock n outer) inner
    ⟨hδ.1,hδ.2.trans (by norm_num)⟩ s hs
  have hp := T.paths n outer _ ht
  refine ⟨hp.1,?_,?_⟩
  · have hd := hp.2.1.comp s (mixedEndpointTime_derivative (A/T.endpointClock n outer) inner s)
    change HasDerivAt _ (mixedFiniteField D.spec
      (D.referenceCertificate.layout (mixedEndpointArguments D.referenceCertificate _ _ _ _),s,_)) s
    rw [mixedEndpointArguments_layout,mixedFiniteEndpoint_field]
    simpa only [Function.comp_def,mul_comm] using! hd
  · change complexify (mixedFiniteArgument D.spec (D.referenceCertificate.layout (mixedEndpointArguments D.referenceCertificate _ _ _ _),s,_)) ∈ D.spec.field.domain
    rw [mixedEndpointArguments_layout,mixedFiniteEndpoint_argument]
    exact hp.2.2

theorem MixedBoundaryLargeEndpointData.secondaryPiece_box (T : MixedBoundaryLargeEndpointData F)
    (A : ℝ) (hA : 0 ≤ A) (n : ℕ) (outer inner : Bool)
    (hcut : 2*A ≤ T.endpointClock n outer) (M N : ℝ)
    (hL : (D.referenceCertificate.layout (T.endpointPoint n outer)).1*(A/T.endpointClock n outer) ≤ M)
    (hW : (D.referenceCertificate.layout (T.endpointPoint n outer)).2.1*(A/T.endpointClock n outer) ≤ N) :
    D.referenceCertificate.layout (T.secondaryPieceArguments A n outer inner) ∈
      mixedFiniteParameterBox D.spec M N C.amplitude T.bound C.parameterSlack := by
  rw [secondaryPieceArguments,mixedEndpointArguments_layout]
  have hδ := layerMiddleShift_mem hA (T.endpointClock_positive n outer) hcut
  exact mixedFiniteEndpointParameters_box (T.endpoint_box n outer) _
    ⟨hδ.1,hδ.2.trans (by norm_num)⟩ inner _ M N
    (T.secondaryPiece_path A hA n outer inner hcut 0 (by norm_num)).1 hL hW

end Hilbert16.RawPackets
