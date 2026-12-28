import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointSeriesData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeLastEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryPieceClocks
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSeriesActual
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The open final-source domain and vanishing finite cut correction -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates} {D : MixedZeroSlopeEndpointData U}
  {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)

namespace MixedZeroSlopeSecondaryOperationData

def lastCutCorrection (O : MixedZeroSlopeSecondaryOperationData T) (x : Space a) : ℝ :=
  (T.cutData.cut/D.normalization.clock (C.layout (O.fullRightArguments x)).1)*
    (C.layout (O.fullRightArguments x)).2.1

def lastFiniteSourceDomain : Set (Space a) :=
  O.firstFiniteSourceDomain ∩ {x | |O.lastCutCorrection x| < 1}

theorem lastEndpoint_admitted {x : Space a} (hx : x ∈ O.fullDomain) :
    O.fullRightArguments x ∈ O.endpointDomain false := hx.2

theorem lastEndpoint_length {x : Space a} (hx : x ∈ O.fullDomain) :
    (C.layout (O.fullRightArguments x)).1 ≠ 0 :=
  (mixedIntegerSeriesCutDomain_length C D.normalization T.cutData.cut
    (O.lastEndpoint_admitted hx).1.1.1).ne'

theorem lastCutCorrection_analytic : AnalyticOnNhd ℝ O.lastCutCorrection O.fullDomain := by
  intro x hx
  have hl := (C.layout.toContinuousLinearMap.analyticAt _).comp (O.fullRightArguments_analytic x hx.1)
  exact (analyticAt_const.div ((analyticAt_fst.comp hl).div_const (c := (D.normalization.scale : ℝ)))
    (O.lastEndpoint_admitted hx).1.1.1.1.ne').mul ((analyticAt_fst.comp analyticAt_snd).comp hl)

theorem lastFiniteSourceDomain_open : IsOpen O.lastFiniteSourceDomain :=
  (O.lastCutCorrection_analytic.mono (fun _ hx => hx.1)).continuousOn.abs.isOpen_inter_preimage
    O.firstFiniteSourceDomain_open isOpen_Iio

/-- The final outer endpoint correction tends to zero along the same
actual sequence. A single open finite-source domain contains its tail.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem lastCutCorrection_actual_limit (full : O.FullComposition) :
    Tendsto (fun n => O.lastCutCorrection (D.originalPoint (T.subsequence (O.subsequence n))))
      atTop (𝓝 0) := by
  have heq (n : ℕ) : O.lastCutCorrection (D.originalPoint (T.subsequence (O.subsequence n))) =
      (C.layout (D.secondaryPieceArguments T.cutData.cut (T.subsequence (O.subsequence n)) false true)).2.1 := by
    unfold lastCutCorrection
    rw [(full.2.2.2.1 _ (full.2.2.2.2.2 n)).2.2.2.1]
    change (T.cutData.cut/D.endpointClock (T.subsequence (O.subsequence n)) false)*
      (C.layout (D.endpointPoint (T.subsequence (O.subsequence n)) false)).2.1 = _
    rw [(D.secondaryPiece_clocks T.cutData.cut _ false true).2]
    exact mul_comm _ _
  have hfun : (fun n => O.lastCutCorrection (D.originalPoint (T.subsequence (O.subsequence n)))) =
      (fun n => (C.layout (D.secondaryPieceArguments T.cutData.cut (T.subsequence (O.subsequence n)) false true)).2.1) :=
    funext heq
  rw [hfun]
  exact ((D.secondaryPiece_clock_limits T.cutData.cut false true).2).comp
    (T.strictMono.comp O.strictMono).tendsto_atTop

theorem lastFiniteSourceDomain_actual (full : O.FullComposition) :
    ∀ᶠ n in atTop, D.originalPoint (T.subsequence (O.subsequence n)) ∈ O.lastFiniteSourceDomain := by
  have hsmall := (O.lastCutCorrection_actual_limit full).abs.eventually
    (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
  exact ((O.firstFiniteSourceDomain_actual full).and hsmall).mono fun _ hn => hn

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
