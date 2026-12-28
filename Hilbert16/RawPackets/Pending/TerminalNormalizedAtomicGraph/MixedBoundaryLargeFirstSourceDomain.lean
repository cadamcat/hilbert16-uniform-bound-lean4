import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliarySelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointSeriesData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFirstEndpointCopy
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullDomain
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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The same first-source cut correction vanishes on the actual selected sequence -/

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

def firstCutCorrection (_O : MixedBoundaryLargeSecondaryOperationData B) (x : Space a) : ℝ :=
  (B.cutData.cut/T.normalization.clock (D.referenceCertificate.layout (F.leftArguments x)).1)*
    (D.referenceCertificate.layout (F.leftArguments x)).2.1

def firstFiniteSourceDomain : Set (Space a) :=
  O.fullDomain ∩ {x | |O.firstCutCorrection x| < 1}

theorem firstEndpoint_admitted {x : Space a} (hx : x ∈ O.fullDomain) :
    F.leftArguments x ∈ O.endpointDomain true := hx.1.1.2

theorem firstCutCorrection_analytic : AnalyticOnNhd ℝ O.firstCutCorrection O.fullDomain := by
  intro x hx
  have hl := (D.referenceCertificate.layout.toContinuousLinearMap.analyticAt _).comp
    (F.leftArguments_analytic hx.1.1.1.1)
  exact (analyticAt_const.div ((analyticAt_fst.comp hl).div_const (c := (T.normalization.scale : ℝ)))
    (O.firstEndpoint_admitted hx).1.1.1.1.ne').mul ((analyticAt_fst.comp analyticAt_snd).comp hl)

theorem firstFiniteSourceDomain_open : IsOpen O.firstFiniteSourceDomain :=
  O.firstCutCorrection_analytic.continuousOn.abs.isOpen_inter_preimage O.fullDomain_open isOpen_Iio

/-- The extra bounded exponential guard holds on a common actual tail;
its old domain remains open, with all coefficient copies independent.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem firstCutCorrection_actual_limit :
    Tendsto (fun n => O.firstCutCorrection (T.originalPoint (B.subsequence (O.subsequence n))))
      atTop (𝓝 0) := by
  have heq (n : ℕ) : O.firstCutCorrection (T.originalPoint (B.subsequence (O.subsequence n))) =
      (D.referenceCertificate.layout (T.secondaryPieceArguments B.cutData.cut
        (B.subsequence (O.subsequence n)) true true)).2.1 := by
    unfold firstCutCorrection
    rw [F.leftArguments_original (T.selection.admitted _)]
    change (B.cutData.cut/T.endpointClock (B.subsequence (O.subsequence n)) true)*
      (D.referenceCertificate.layout (T.endpointPoint (B.subsequence (O.subsequence n)) true)).2.1 = _
    rw [(T.secondaryPiece_clocks B.cutData.cut _ true true).2]
    exact mul_comm _ _
  have hfun := funext heq
  rw [hfun]
  exact ((T.secondaryPiece_clock_limits B.cutData.cut true true).2).comp
    (B.strictMono.comp O.strictMono).tendsto_atTop

theorem firstFiniteSourceDomain_actual (full : O.FullComposition) :
    ∀ᶠ n in atTop, T.originalPoint (B.subsequence (O.subsequence n)) ∈ O.firstFiniteSourceDomain := by
  have hsmall := (O.firstCutCorrection_actual_limit.abs).eventually
    (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
  exact hsmall.mono fun n hn => ⟨full.2.2.2.2.2 n,hn⟩

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
