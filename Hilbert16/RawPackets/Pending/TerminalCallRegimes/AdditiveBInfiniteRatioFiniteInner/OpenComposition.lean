import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ActualMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OpenSegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ArgumentBlockCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ArgumentGraphValues
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CenterSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ClockAnalytic
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LeftOperationExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LogClockValues
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.OpenReanchoredTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoredPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.TwoCallGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Exact four-piece composition on the original independent open base -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.PowerAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  {xseq : ℕ → Space a} (D : InfiniteRatioCenterData C xseq) (Qc : ResidualSourceKernel D.spec)
  {χ : Space S.slow.count} {η : Space S.ordinaryDimension} {δ M : ℝ}
  (R : SegmentFieldRoom S D.reference χ η δ M) (Qr : SegmentKernel R)
  (working : (PrimitiveCertificate.additiveB S C).WorkingRoom)
  {k : ℕ} {T : ℝ} (hT : 0 < T) (leftOp rightOp : BoundedAnalyticOperation (segmentCount S))

include working

/-- Actual source uniqueness gives the old transfer identity throughout
the full open base. Both source calls and both ordinary balls are admitted
by independent ambient guards before imposing any graph equations.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:734–778. -/
theorem twoCallGraph_original_identity
    (hleft : ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
      segmentPoint C y 0 u T ∈ Metric.ball leftOp.center leftOp.radius →
      leftOp.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T))
    (hright : ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
      segmentPoint C y 0 u T ∈ Metric.ball rightOp.center rightOp.radius →
      rightOp.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T))
    {x : Space a}
    (hx : x ∈ (twoCallGraph C k T hT leftOp Qc.primitive Qr.primitive D.reference rightOp).base) :
    (lastStripExpression C k T Qc.primitive Qr.primitive D.reference rightOp).eval
      (Fin.append x ((twoCallGraph C k T hT leftOp Qc.primitive Qr.primitive D.reference rightOp).branch x)) =
        K.transfer x := by
  let G := twoCallGraph C k T hT leftOp Qc.primitive Qr.primitive D.reference rightOp
  let z := Fin.append x (G.branch x)
  have hzval : z = Fin.append x ((rightArgumentGraph C k T hT leftOp Qc.primitive D.reference).branch x) := rfl
  have hz : z ∈ G.ambient := (G.tied x hx).1
  have hgc : x ∈ (centralArgumentGraph C k T hT leftOp).base := hx.1.1
  have hcut : x ∈ cutDomain C k T := ((centralArgumentGraph_base C k T hT leftOp x).mp hgc).1
  have hca := twoCallFamily_central_arguments C hT leftOp Qc.primitive Qr.primitive D.reference hleft hgc
  have hadc : reanchoredPoint (S := S) C x T (additiveBActionLength C x / k - T) ∈ Qc.kernel.domain := by
    have h := twoCallGraph_calls_admitted C k T hT leftOp Qc.primitive Qr.primitive D.reference rightOp z hz 0
    change (twoCallFamily (a := a) (S := S) Qc.primitive Qr.primitive 0).arguments z ∈ Qc.kernel.domain at h
    rwa [hzval, hca] at h
  have hpc : Qc.kernel.transfer
      (reanchoredPoint (S := S) C x T (additiveBActionLength C x / k - T)) =
        additiveBActionState C x (additiveBActionLength C x / k) := by
    have he : T + (additiveBActionLength C x / k - T) = additiveBActionLength C x / k := by ring
    have hi := reanchored_source_open_transfer C D Qc working hcut.1 hT.le
      (sub_nonneg.mpr hcut.2.1.le) (by linarith only [hcut.2.2, hT]) hadc
    simpa only [he] using hi
  have hra := rightArgumentGraph_actual_arguments C hT leftOp Qc.primitive D.reference Qr.primitive hleft hgc hpc
  have hadr : segmentPoint C x D.reference (additiveBActionLength C x / k)
      (additiveBActionLength C x - T - additiveBActionLength C x / k) ∈ Qr.room.domain := by
    have h := twoCallGraph_calls_admitted C k T hT leftOp Qc.primitive Qr.primitive D.reference rightOp z hz 1
    change (argumentBlockCall a (7 + bDim S) Qr.primitive).arguments z ∈ Qr.room.domain at h
    rwa [hzval, hra] at h
  have hpr : Qr.primitive.kernel.transfer
      ((argumentBlockCall a (7 + bDim S) Qr.primitive).arguments z) =
        additiveBActionState C x (additiveBActionLength C x - T) - D.reference := by
    rw [hzval, hra]
    change Qr.room.kernel.transfer
      (segmentPoint C x D.reference (additiveBActionLength C x / k)
        (additiveBActionLength C x - T - additiveBActionLength C x / k)) = _
    have he : additiveBActionLength C x / k +
        (additiveBActionLength C x - T - additiveBActionLength C x / k) = additiveBActionLength C x - T := by ring
    have hi := original_segment_open_transfer C R working hcut.1 Qr
      (by linarith only [hcut.2.1, hT]) (sub_nonneg.mpr hcut.2.2.le)
      (by linarith only [hT]) hadr
    rw [he] at hi
    exact hi
  have hlast := lastStripArguments_value C hT leftOp Qc.primitive Qr.primitive D.reference hcut hpr
  have hreg := twoCallGraph_expression_regular C k T hT leftOp Qc.primitive Qr.primitive D.reference rightOp z hz
  have hb : segmentPoint C x 0 (additiveBActionLength C x - T) T ∈
      Metric.ball rightOp.center rightOp.radius := hlast ▸ hreg.2
  change rightOp.value (fun j => (lastStripArguments C k T Qc.primitive Qr.primitive D.reference j).eval z) = _
  rw [hzval, hlast]
  have ho := hright x hcut.1 (additiveBActionLength C x - T)
    (by linarith only [hcut.2.1, hcut.2.2, hT]) (by linarith) hb
  rw [sub_add_cancel, original_action_output C hcut.1] at ho
  exact ho

end Hilbert16.RawPackets.AdditiveBActionNormalization
