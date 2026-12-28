import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointSeriesData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeLastEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryPieceClocks
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSeriesActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The open final-source domain and vanishing finite cut correction -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}
  {T : MixedBoundaryLargeEndpointData F} {B : MixedBoundaryLargeSecondaryCallData T}
  (O : MixedBoundaryLargeSecondaryOperationData B)

namespace MixedBoundaryLargeSecondaryOperationData

def lastCutCorrection (O : MixedBoundaryLargeSecondaryOperationData B) (x : Space a) : ℝ :=
  (B.cutData.cut/T.normalization.clock (D.referenceCertificate.layout (O.fullRightArguments x)).1)*
    (D.referenceCertificate.layout (O.fullRightArguments x)).2.1

def lastFiniteSourceDomain : Set (Space a) :=
  O.firstFiniteSourceDomain ∩ {x | |O.lastCutCorrection x| < 1}

theorem lastEndpoint_admitted {x : Space a} (hx : x ∈ O.fullDomain) :
    O.fullRightArguments x ∈ O.endpointDomain false := hx.2

theorem lastEndpoint_length {x : Space a} (hx : x ∈ O.fullDomain) :
    (D.referenceCertificate.layout (O.fullRightArguments x)).1 ≠ 0 :=
  (mixedIntegerSeriesCutDomain_length D.referenceCertificate T.normalization B.cutData.cut
    (O.lastEndpoint_admitted hx).1.1.1).ne'

theorem lastCutCorrection_analytic : AnalyticOnNhd ℝ O.lastCutCorrection O.fullDomain := by
  intro x hx
  have hl := (D.referenceCertificate.layout.toContinuousLinearMap.analyticAt _).comp (O.fullRightArguments_analytic x hx.1)
  exact (analyticAt_const.div ((analyticAt_fst.comp hl).div_const (c := (T.normalization.scale : ℝ)))
    (O.lastEndpoint_admitted hx).1.1.1.1.ne').mul ((analyticAt_fst.comp analyticAt_snd).comp hl)

theorem lastFiniteSourceDomain_open : IsOpen O.lastFiniteSourceDomain :=
  (O.lastCutCorrection_analytic.mono (fun _ hx => hx.1)).continuousOn.abs.isOpen_inter_preimage
    O.firstFiniteSourceDomain_open isOpen_Iio

/-- The final outer endpoint correction tends to zero along the same
actual sequence. A single open finite-source domain contains its tail.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem lastCutCorrection_actual_limit (full : O.FullComposition) :
    Tendsto (fun n => O.lastCutCorrection (T.originalPoint (B.subsequence (O.subsequence n))))
      atTop (𝓝 0) := by
  have heq (n : ℕ) : O.lastCutCorrection (T.originalPoint (B.subsequence (O.subsequence n))) =
      (D.referenceCertificate.layout (T.secondaryPieceArguments B.cutData.cut (B.subsequence (O.subsequence n)) false true)).2.1 := by
    unfold lastCutCorrection
    rw [(full.2.2.2.1 _ (full.2.2.2.2.2 n)).2.2.2.1]
    change (B.cutData.cut/T.endpointClock (B.subsequence (O.subsequence n)) false)*
      (D.referenceCertificate.layout (T.endpointPoint (B.subsequence (O.subsequence n)) false)).2.1 = _
    rw [(T.secondaryPiece_clocks B.cutData.cut _ false true).2]
    exact mul_comm _ _
  have hfun : (fun n => O.lastCutCorrection (T.originalPoint (B.subsequence (O.subsequence n)))) =
      (fun n => (D.referenceCertificate.layout (T.secondaryPieceArguments B.cutData.cut (B.subsequence (O.subsequence n)) false true)).2.1) :=
    funext heq
  rw [hfun]
  exact ((T.secondaryPiece_clock_limits B.cutData.cut false true).2).comp
    (B.strictMono.comp O.strictMono).tendsto_atTop

theorem lastFiniteSourceDomain_actual (full : O.FullComposition) :
    ∀ᶠ n in atTop, T.originalPoint (B.subsequence (O.subsequence n)) ∈ O.lastFiniteSourceDomain := by
  have hsmall := (O.lastCutCorrection_actual_limit full).abs.eventually
    (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
  exact ((O.firstFiniteSourceDomain_actual full).and hsmall).mono fun _ hn => hn

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
