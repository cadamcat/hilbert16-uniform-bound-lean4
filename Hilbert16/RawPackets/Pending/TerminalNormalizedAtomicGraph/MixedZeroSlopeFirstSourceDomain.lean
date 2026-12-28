import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstEndpointCopyGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointSeriesData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryPieceClocks
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSeriesActual
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The open first-source domain and its vanishing finite cut correction -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates} {D : MixedZeroSlopeEndpointData U}
  {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)

namespace MixedZeroSlopeSecondaryOperationData

def firstCutCorrection (_O : MixedZeroSlopeSecondaryOperationData T) (x : Space a) : ℝ :=
  (T.cutData.cut/D.normalization.clock (C.layout (mixedUndampedLeftArguments C U.cut x)).1)*
    (C.layout (mixedUndampedLeftArguments C U.cut x)).2.1

def firstFiniteSourceDomain : Set (Space a) :=
  O.fullDomain ∩ {x | |O.firstCutCorrection x| < 1}

theorem firstEndpoint_admitted {x : Space a} (hx : x ∈ O.fullDomain) :
    mixedUndampedLeftArguments C U.cut x ∈ O.endpointDomain true := hx.1.1.2

theorem firstCutCorrection_analytic : AnalyticOnNhd ℝ O.firstCutCorrection O.fullDomain := by
  intro x hx
  have hl := (C.layout.toContinuousLinearMap.analyticAt _).comp
    (mixedUndampedLeftArguments_analytic C U.cut x hx.1.1.1.1)
  exact (analyticAt_const.div ((analyticAt_fst.comp hl).div_const (c := (D.normalization.scale : ℝ)))
    (O.firstEndpoint_admitted hx).1.1.1.1.ne').mul ((analyticAt_fst.comp analyticAt_snd).comp hl)

theorem firstFiniteSourceDomain_open : IsOpen O.firstFiniteSourceDomain :=
  O.firstCutCorrection_analytic.continuousOn.abs.isOpen_inter_preimage O.fullDomain_open isOpen_Iio

/-- The same actual first endpoint admits a vanishing cut correction.
This supplies the bounded analytic exponential guard without changing
any source, operation or argument sequence.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem firstCutCorrection_actual_limit :
    Tendsto (fun n => O.firstCutCorrection (D.originalPoint (T.subsequence (O.subsequence n))))
      atTop (𝓝 0) := by
  have heq (n : ℕ) : O.firstCutCorrection (D.originalPoint (T.subsequence (O.subsequence n))) =
      (C.layout (D.secondaryPieceArguments T.cutData.cut (T.subsequence (O.subsequence n)) true true)).2.1 := by
    unfold firstCutCorrection
    rw [mixedUndampedLeftArguments_original C U
      (x := D.originalPoint (T.subsequence (O.subsequence n)))
      (D.selection.admitted (T.subsequence (O.subsequence n))),
      (D.secondaryPiece_clocks T.cutData.cut _ true true).2]
    exact mul_comm _ _
  have hfun : (fun n => O.firstCutCorrection (D.originalPoint (T.subsequence (O.subsequence n)))) =
      (fun n => (C.layout (D.secondaryPieceArguments T.cutData.cut (T.subsequence (O.subsequence n)) true true)).2.1) :=
    funext heq
  rw [hfun]
  exact ((D.secondaryPiece_clock_limits T.cutData.cut true true).2).comp
    (T.strictMono.comp O.strictMono).tendsto_atTop

theorem firstFiniteSourceDomain_actual (full : O.FullComposition) :
    ∀ᶠ n in atTop, D.originalPoint (T.subsequence (O.subsequence n)) ∈ O.firstFiniteSourceDomain := by
  have hsmall := (O.firstCutCorrection_actual_limit.abs).eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
  exact hsmall.mono fun n hn => ⟨full.2.2.2.2.2 n,hn⟩

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
