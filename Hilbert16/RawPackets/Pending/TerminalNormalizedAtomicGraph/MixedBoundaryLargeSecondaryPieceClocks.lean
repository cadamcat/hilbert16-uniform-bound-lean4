import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliarySelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Fixed length and vanishing second clock for the four bounded strips -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}

/-- Both strips of both endpoint paths have the same fixed first clock.
Their second clocks retain the exact old bounded coefficient copy.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789. -/
theorem MixedBoundaryLargeEndpointData.secondaryPiece_clocks (T : MixedBoundaryLargeEndpointData F)
    (A : ℝ) (n : ℕ) (outer inner : Bool) :
    (D.referenceCertificate.layout (T.secondaryPieceArguments A n outer inner)).1 = (T.normalization.scale : ℝ)*A ∧
    (D.referenceCertificate.layout (T.secondaryPieceArguments A n outer inner)).2.1 =
      (D.referenceCertificate.layout (T.endpointPoint n outer)).2.1*(A/T.endpointClock n outer) := by
  rw [secondaryPieceArguments,mixedEndpointArguments_layout]
  refine ⟨?_,rfl⟩
  change (D.referenceCertificate.layout (T.endpointPoint n outer)).1*(A/T.endpointClock n outer) = _
  calc _ = ((T.normalization.scale : ℝ)*T.endpointClock n outer)*(A/T.endpointClock n outer) :=
      congrArg (fun L => L*(A/T.endpointClock n outer))
        (T.normalization.scale_mul_clock (D.referenceCertificate.layout (T.endpointPoint n outer)).1).symm
    _ = (T.normalization.scale : ℝ)*((A/T.endpointClock n outer)*T.endpointClock n outer) := by ring
    _ = _ := by rw [div_mul_cancel₀ A (T.endpointClock_positive n outer).ne']

theorem MixedBoundaryLargeEndpointData.secondaryPiece_clock_limits (T : MixedBoundaryLargeEndpointData F)
    (A : ℝ) (outer inner : Bool) :
    Tendsto (fun n => (D.referenceCertificate.layout (T.secondaryPieceArguments A n outer inner)).1)
      atTop (𝓝 ((T.normalization.scale : ℝ)*A)) ∧
    Tendsto (fun n => (D.referenceCertificate.layout (T.secondaryPieceArguments A n outer inner)).2.1) atTop (𝓝 0) := by
  have hd := (layer_middle_clock_and_shift_limits _ (T.endpointClock_large outer) A).2
  constructor
  · simpa only [(T.secondaryPiece_clocks A _ outer inner).1] using
      (tendsto_const_nhds (x := (T.normalization.scale : ℝ)*A) :
        Tendsto (fun _ : ℕ => (T.normalization.scale : ℝ)*A) atTop (𝓝 _))
  · simpa only [(T.secondaryPiece_clocks A _ outer inner).2,mul_zero] using
      (T.finite outer).mul hd

/-- One finite clock box contains all four actual bounded strips and
retains their whole original working-state trajectories.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–789. -/
theorem MixedBoundaryLargeSecondaryCallData.piece_box {T : MixedBoundaryLargeEndpointData F}
    (B : MixedBoundaryLargeSecondaryCallData T) :
    ∃ M N : ℝ, ∀ n (outer inner : Bool),
      D.referenceCertificate.layout (T.secondaryPieceArguments B.cutData.cut (B.subsequence n) outer inner) ∈
        mixedFiniteParameterBox D.spec M N C.amplitude T.bound C.parameterSlack := by
  have bounded (outer : Bool) : ∃ N : ℝ, ∀ n,
      (D.referenceCertificate.layout (T.endpointPoint (B.subsequence n) outer)).2.1*
        (B.cutData.cut/T.endpointClock (B.subsequence n) outer) ≤ N := by
    have h := ((T.secondaryPiece_clock_limits B.cutData.cut outer true).2).comp B.strictMono.tendsto_atTop
    obtain ⟨N,hN⟩ := h.bddAbove_range
    refine ⟨N,?_⟩
    intro n
    simpa only [(T.secondaryPiece_clocks B.cutData.cut _ outer true).2,Function.comp_apply] using! hN (mem_range_self n)
  choose N hN using bounded
  refine ⟨(T.normalization.scale : ℝ)*B.cutData.cut,max (N true) (N false),?_⟩
  intro n outer inner
  apply T.secondaryPiece_box B.cutData.cut B.cutData.positive.le (B.subsequence n) outer inner
    (B.tail n outer).1.le
  · have h := (T.secondaryPiece_clocks B.cutData.cut (B.subsequence n) outer inner).1
    rw [MixedBoundaryLargeEndpointData.secondaryPieceArguments,mixedEndpointArguments_layout] at h
    exact h.le
  · exact (hN outer n).trans (by cases outer <;> simp)

end Hilbert16.RawPackets
