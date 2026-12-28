import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryPieces
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Fixed length and vanishing second clock for the four bounded strips -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates}

/-- Both strips of both endpoint paths have the same fixed first clock.
Their second clocks retain the exact old bounded coefficient copy.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789. -/
theorem MixedZeroSlopeEndpointData.secondaryPiece_clocks (D : MixedZeroSlopeEndpointData U)
    (A : ℝ) (n : ℕ) (outer inner : Bool) :
    (C.layout (D.secondaryPieceArguments A n outer inner)).1 = (D.normalization.scale : ℝ)*A ∧
    (C.layout (D.secondaryPieceArguments A n outer inner)).2.1 =
      (C.layout (D.endpointPoint n outer)).2.1*(A/D.endpointClock n outer) := by
  rw [secondaryPieceArguments,mixedEndpointArguments_layout]
  refine ⟨?_,rfl⟩
  change (C.layout (D.endpointPoint n outer)).1*(A/D.endpointClock n outer) = _
  calc _ = ((D.normalization.scale : ℝ)*D.endpointClock n outer)*(A/D.endpointClock n outer) :=
      congrArg (fun L => L*(A/D.endpointClock n outer))
        (D.normalization.scale_mul_clock (C.layout (D.endpointPoint n outer)).1).symm
    _ = (D.normalization.scale : ℝ)*((A/D.endpointClock n outer)*D.endpointClock n outer) := by ring
    _ = _ := by rw [div_mul_cancel₀ A (D.endpointClock_positive n outer).ne']

theorem MixedZeroSlopeEndpointData.secondaryPiece_clock_limits (D : MixedZeroSlopeEndpointData U)
    (A : ℝ) (outer inner : Bool) :
    Tendsto (fun n => (C.layout (D.secondaryPieceArguments A n outer inner)).1)
      atTop (𝓝 ((D.normalization.scale : ℝ)*A)) ∧
    Tendsto (fun n => (C.layout (D.secondaryPieceArguments A n outer inner)).2.1) atTop (𝓝 0) := by
  have hd := (layer_middle_clock_and_shift_limits _ (D.endpointClock_large outer) A).2
  constructor
  · simpa only [(D.secondaryPiece_clocks A _ outer inner).1] using
      (tendsto_const_nhds (x := (D.normalization.scale : ℝ)*A) :
        Tendsto (fun _ : ℕ => (D.normalization.scale : ℝ)*A) atTop (𝓝 _))
  · simpa only [(D.secondaryPiece_clocks A _ outer inner).2,mul_zero] using
      (D.finite outer).mul hd

/-- One finite clock box contains all four actual bounded strips and
retains their whole original working-state trajectories.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–789. -/
theorem MixedZeroSlopeSecondaryCallData.piece_box {D : MixedZeroSlopeEndpointData U}
    (T : MixedZeroSlopeSecondaryCallData D) :
    ∃ M N : ℝ, ∀ n (outer inner : Bool),
      C.layout (D.secondaryPieceArguments T.cutData.cut (T.subsequence n) outer inner) ∈
        mixedFiniteParameterBox S M N C.amplitude D.bound C.parameterSlack := by
  have bounded (outer : Bool) : ∃ N : ℝ, ∀ n,
      (C.layout (D.endpointPoint (T.subsequence n) outer)).2.1*
        (T.cutData.cut/D.endpointClock (T.subsequence n) outer) ≤ N := by
    have h := ((D.secondaryPiece_clock_limits T.cutData.cut outer true).2).comp T.strictMono.tendsto_atTop
    obtain ⟨N,hN⟩ := h.bddAbove_range
    refine ⟨N,?_⟩
    intro n
    simpa only [(D.secondaryPiece_clocks T.cutData.cut _ outer true).2,Function.comp_apply] using! hN (mem_range_self n)
  choose N hN using bounded
  refine ⟨(D.normalization.scale : ℝ)*T.cutData.cut,max (N true) (N false),?_⟩
  intro n outer inner
  apply D.secondaryPiece_box T.cutData.cut T.cutData.positive.le (T.subsequence n) outer inner
    (T.tail n outer).1.le
  · have h := (D.secondaryPiece_clocks T.cutData.cut (T.subsequence n) outer inner).1
    rw [MixedZeroSlopeEndpointData.secondaryPieceArguments,mixedEndpointArguments_layout] at h
    exact h.le
  · exact (hN outer n).trans (by cases outer <;> simp)

end Hilbert16.RawPackets
