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
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Admission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionDomains
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.OpenCentralTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Recenter
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.StateArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # The five-piece identity on the original open domain

Universal original-domain flow identities identify the successive new
states with the original trajectory, after independent admission is known.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.PowerAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (c T w : ℝ) (A B : BoundedAnalyticOperation (segmentCount S))
  {χl χr : Space S.slow.count} {ηl ηr : Space S.ordinaryDimension} {δl Ml δr Mr : ℝ}
  (Rl : SegmentFieldRoom S w χl ηl δl Ml) (Ql : SegmentKernel Rl)
  (Rr : SegmentFieldRoom S w χr ηr δr Mr) (Qr : SegmentKernel Rr)
  (η : Space S.ordinaryDimension) (hw : |w - S.stateCenter| < S.stateRadius)
  (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
  (Qc : LargeInnerResidualSourceKernel (recenterResidualSpec S w η hw hη))

/-- Every recursively evaluated independent argument is its exact native
original argument on the complete successive admission domain. -/
theorem fivePiece_native_arguments
    (working : (PrimitiveCertificate.additiveB S C).WorkingRoom) (hc : 1 < c) (hT : 0 ≤ T)
    (hA : ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
      segmentPoint C y 0 u T ∈ Metric.ball A.center A.radius →
      A.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T))
    {x : Space a} (hx : x ∈ fivePieceDomain C c T w A B Ql.room.kernel Qc.kernel Qr.room.kernel) :
    let s := multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c
    let r := multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c
    fivePieceFirstArguments C T x = segmentPoint C x 0 0 T ∧
    fivePieceLeftArguments C c T w A x = segmentPoint C x w T (s - T) ∧
    fivePieceCentralArguments (S := S) C c T w A Ql.room.kernel.transfer x = multiplicativeArgument (S := S) C c x ∧
    fivePieceRightArguments C c T w A Ql.room.kernel.transfer Qc.kernel.transfer x =
      segmentPoint C x w r (additiveBActionLength C x - T - r) ∧
    fivePieceLastArguments C c T w A Ql.room.kernel.transfer Qc.kernel.transfer Qr.room.kernel.transfer x =
      segmentPoint C x 0 (additiveBActionLength C x - T) T := by
  let s := multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c
  let r := multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c
  have ho := hx.1.1.1.1.1
  change x ∈ K.domain ∧ T < s ∧ s < r ∧ r < additiveBActionLength C x - T at ho
  have hfit : T ≤ additiveBActionLength C x := by
    linarith only [ho.2.1, ho.2.2.1, ho.2.2.2, hT]
  have hf := fivePieceFirstArguments_original C T ho.1
  have hAball := hx.1.1.1.1.2
  change fivePieceFirstArguments C T x ∈ Metric.ball A.center A.radius at hAball
  rw [hf] at hAball
  have hAval : A.value (fivePieceFirstArguments C T x) = additiveBActionState C x T := by
    rw [hf]
    simpa only [zero_add] using hA x ho.1 0 le_rfl (by simpa only [zero_add] using hfit) hAball
  have hl : fivePieceLeftArguments C c T w A x = segmentPoint C x w T (s - T) := by
    unfold fivePieceLeftArguments
    rw [hAval]
    exact segmentStatePoint_original C x w T (s - T)
  have hlad := hx.1.1.1.2
  change fivePieceLeftArguments C c T w A x ∈ Ql.room.domain at hlad
  rw [hl] at hlad
  have hsuml : T + (s - T) = s := by ring
  have hlval : w + Ql.room.kernel.transfer (fivePieceLeftArguments C c T w A x) =
      additiveBActionState C x s := by
    have hid := original_segment_open_transfer C Rl working ho.1 Ql hT
      (show 0 ≤ s - T by linarith only [ho.2.1])
      (show T + (s - T) ≤ additiveBActionLength C x by
        rw [hsuml]; linarith only [ho.2.2.1, ho.2.2.2, hT]) hlad
    rw [hsuml] at hid
    rw [hl, hid]
    ring
  have hcen : fivePieceCentralArguments (S := S) C c T w A Ql.room.kernel.transfer x =
      multiplicativeArgument (S := S) C c x := by
    unfold fivePieceCentralArguments
    rw [hlval]
    exact multiplicativeStateArgument_original C c x
  have hcad := hx.1.1.2
  change fivePieceCentralArguments (S := S) C c T w A Ql.room.kernel.transfer x ∈ Qc.kernel.domain at hcad
  rw [hcen] at hcad
  have hcval : Qc.kernel.transfer (fivePieceCentralArguments (S := S) C c T w A Ql.room.kernel.transfer x) =
      additiveBActionState C x r := by
    rw [hcen]
    exact multiplicative_source_open_transfer C w η hw hη Qc c hc working ho.1 hcad
      (by linarith only [ho.2.2.2, hT])
  have hr : fivePieceRightArguments C c T w A Ql.room.kernel.transfer Qc.kernel.transfer x =
      segmentPoint C x w r (additiveBActionLength C x - T - r) := by
    unfold fivePieceRightArguments
    rw [hcval]
    exact segmentStatePoint_original C x w r (additiveBActionLength C x - T - r)
  have hrad := hx.1.2
  change fivePieceRightArguments C c T w A Ql.room.kernel.transfer Qc.kernel.transfer x ∈ Qr.room.domain at hrad
  rw [hr] at hrad
  have hsumr : r + (additiveBActionLength C x - T - r) = additiveBActionLength C x - T := by ring
  have hrval : w + Qr.room.kernel.transfer
      (fivePieceRightArguments C c T w A Ql.room.kernel.transfer Qc.kernel.transfer x) =
      additiveBActionState C x (additiveBActionLength C x - T) := by
    have hid := original_segment_open_transfer C Rr working ho.1 Qr
      (show 0 ≤ r by linarith only [ho.2.1, ho.2.2.1, hT])
      (show 0 ≤ additiveBActionLength C x - T - r by linarith only [ho.2.2.2])
      (show r + (additiveBActionLength C x - T - r) ≤ additiveBActionLength C x by
        rw [hsumr]; linarith only [hT]) hrad
    rw [hsumr] at hid
    rw [hr, hid]
    ring
  have hb : fivePieceLastArguments C c T w A Ql.room.kernel.transfer Qc.kernel.transfer Qr.room.kernel.transfer x =
      segmentPoint C x 0 (additiveBActionLength C x - T) T := by
    unfold fivePieceLastArguments
    rw [hrval]
    exact segmentStatePoint_original C x 0 (additiveBActionLength C x - T) T
  exact ⟨hf, hl, hcen, hr, hb⟩

/-- The complete composition is the original kernel on its open old base. -/
theorem fivePiece_transfer_identity
    (working : (PrimitiveCertificate.additiveB S C).WorkingRoom) (hc : 1 < c) (hT : 0 ≤ T)
    (hops : ∀ op ∈ [A, B], ∀ y ∈ K.domain, ∀ u : ℝ,
      0 ≤ u → u + T ≤ additiveBActionLength C y →
      segmentPoint C y 0 u T ∈ Metric.ball op.center op.radius →
      op.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T))
    {x : Space a} (hx : x ∈ fivePieceDomain C c T w A B Ql.room.kernel Qc.kernel Qr.room.kernel) :
    K.transfer x = fivePieceTransfer C c T w A B
      Ql.room.kernel.transfer Qc.kernel.transfer Qr.room.kernel.transfer x := by
  have hn := fivePiece_native_arguments C c T w A B Rl Ql Rr Qr η hw hη Qc
    working hc hT (hops A (by simp)) hx
  have ho := hx.1.1.1.1.1
  have hball := hx.2
  change fivePieceLastArguments C c T w A Ql.room.kernel.transfer Qc.kernel.transfer Qr.room.kernel.transfer x ∈
    Metric.ball B.center B.radius at hball
  rw [hn.2.2.2.2] at hball
  have he := hops B (by simp) x ho.1 (additiveBActionLength C x - T)
    (by linarith only [ho.2.1, ho.2.2.1, ho.2.2.2, hT])
    (by linarith only []) hball
  rw [sub_add_cancel, original_action_output C ho.1] at he
  change K.transfer x = B.value _
  rw [hn.2.2.2.2]
  exact he.symm

end Hilbert16.RawPackets.AdditiveBActionNormalization
