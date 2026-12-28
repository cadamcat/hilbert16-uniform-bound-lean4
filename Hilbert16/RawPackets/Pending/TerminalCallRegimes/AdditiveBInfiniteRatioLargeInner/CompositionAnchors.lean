import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Admission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionDomains
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionIdentity
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Endpoints
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.MultiplicativeProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Recenter
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SegmentAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SideParameters
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SlowScale
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.StateArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Original anchors in the open five-piece domain

The actual source admissions give strict clock order. The retained native
transfer values then identify every recursive argument at the same anchor.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.PowerAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (c T w : ℝ)
  {χl χr : Space S.slow.count} {ηl ηr : Space S.ordinaryDimension} {δl Ml δr Mr : ℝ}
  (Rl : SegmentFieldRoom S w χl ηl δl Ml) (Ql : SegmentKernel Rl)
  (Rr : SegmentFieldRoom S w χr ηr δr Mr) (Qr : SegmentKernel Rr)
  (η : Space S.ordinaryDimension) (hw : |w - S.stateCenter| < S.stateRadius)
  (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
  (Qc : LargeInnerResidualSourceKernel (recenterResidualSpec S w η hw hη))

/-- The three actual native source admissions already give strict cut order. -/
theorem fivePieceClockDomain_of_sources (hc : 1 < c) {x : Space a} (hx : x ∈ K.domain)
    (hl : segmentPoint C x w T
      (multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c - T) ∈ Ql.room.domain)
    (hcen : multiplicativeArgument (S := S) C c x ∈ Qc.kernel.domain)
    (hr : segmentPoint C x w
      (multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c)
      (additiveBActionLength C x - T -
        multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c) ∈ Qr.room.domain) :
    x ∈ fivePieceClockDomain C c T := by
  have hleft := Ql.threshold_positive.trans ((action_segment_mem_iff C Ql x _ _).mp hl).1
  have hright := Qr.threshold_positive.trans ((action_segment_mem_iff C Qr x _ _).mp hr).1
  have hm := additiveB_admitted_action_ratio C hx
  have hbox := hcen
  rw [Qc.domain_eq] at hbox
  change multiplicativeArgument (S := S) C c x ∈ admitBox S.slow.count S.left.count
    S.right.count S.ordinaryDimension Qc.room.thr Qc.room.amp Qc.room.inRad Qc.room.pSlack w η at hbox
  have hguard := ((multiplicativeArgument_mem_admitBox C c x Qc.room.thr Qc.room.amp
    Qc.room.inRad Qc.room.pSlack w η).mp hbox).2.1
  have hq := mul_pos (zero_lt_one.trans hc) hm.1
  have hgap := multiplicative_cut_gap (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c
  exact ⟨hx, by linarith only [hleft], by linarith only [hguard, hq, hgap],
    by linarith only [hright]⟩

variable (A B : BoundedAnalyticOperation (segmentCount S))
  (Kl : ScalarKernel (segmentCount S)) (Kc : ScalarKernel (bDim S))
  (Kr : ScalarKernel (segmentCount S))

/-- Actual native admission and transfer values put the SAME original
anchor in the full recursive open domain. -/
theorem fivePieceDomain_of_native_values {x : Space a}
    (hclock : x ∈ fivePieceClockDomain C c T)
    (hAad : segmentPoint C x 0 0 T ∈ Metric.ball A.center A.radius)
    (hAval : A.value (segmentPoint C x 0 0 T) = additiveBActionState C x T)
    (hlad : segmentPoint C x w T
      (multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c - T) ∈ Kl.domain)
    (hlval : Kl.transfer (segmentPoint C x w T
      (multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c - T)) =
      additiveBActionState C x
        (T + (multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c - T)) - w)
    (hcad : multiplicativeArgument (S := S) C c x ∈ Kc.domain)
    (hcval : Kc.transfer (multiplicativeArgument (S := S) C c x) =
      additiveBActionState C x
        (multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c))
    (hrad : segmentPoint C x w
      (multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c)
      (additiveBActionLength C x - T -
        multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c) ∈ Kr.domain)
    (hrval : Kr.transfer (segmentPoint C x w
      (multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c)
      (additiveBActionLength C x - T -
        multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c)) =
      additiveBActionState C x
        (multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c +
          (additiveBActionLength C x - T -
            multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c)) - w)
    (hBad : segmentPoint C x 0 (additiveBActionLength C x - T) T ∈ Metric.ball B.center B.radius) :
    x ∈ fivePieceDomain C c T w A B Kl Kc Kr := by
  let s := multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c
  let r := multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c
  have hf := fivePieceFirstArguments_original C T hclock.1
  have hentry : x ∈ fivePieceEntryDomain C c T A := ⟨hclock, by simpa only [Set.mem_preimage, hf] using hAad⟩
  have hAval' : A.value (fivePieceFirstArguments C T x) = additiveBActionState C x T := by
    rwa [hf]
  have hl : fivePieceLeftArguments C c T w A x = segmentPoint C x w T (s - T) := by
    unfold fivePieceLeftArguments
    rw [hAval']
    exact segmentStatePoint_original C x w T (s - T)
  have hleft : x ∈ fivePieceLeftDomain C c T w A Kl := ⟨hentry, by simpa only [Set.mem_preimage, hl] using hlad⟩
  have hlout : w + Kl.transfer (fivePieceLeftArguments C c T w A x) = additiveBActionState C x s := by
    have hsum : T + (s - T) = s := by ring
    rw [hl, hlval, hsum]
    ring
  have hcen : fivePieceCentralArguments C c T w A Kl.transfer x =
      multiplicativeArgument (S := S) C c x := by
    unfold fivePieceCentralArguments
    rw [hlout]
    exact multiplicativeStateArgument_original C c x
  have hcentral : x ∈ fivePieceCentralDomain C c T w A Kl Kc := ⟨hleft, by simpa only [Set.mem_preimage, hcen] using hcad⟩
  have hcout : Kc.transfer (fivePieceCentralArguments C c T w A Kl.transfer x) =
      additiveBActionState C x r := by rwa [hcen]
  have hr : fivePieceRightArguments C c T w A Kl.transfer Kc.transfer x =
      segmentPoint C x w r (additiveBActionLength C x - T - r) := by
    unfold fivePieceRightArguments
    rw [hcout]
    exact segmentStatePoint_original C x w r (additiveBActionLength C x - T - r)
  have hright : x ∈ fivePieceRightDomain C c T w A Kl Kc Kr := ⟨hcentral, by simpa only [Set.mem_preimage, hr] using hrad⟩
  have hrout : w + Kr.transfer (fivePieceRightArguments C c T w A Kl.transfer Kc.transfer x) =
      additiveBActionState C x (additiveBActionLength C x - T) := by
    have hsum : r + (additiveBActionLength C x - T - r) = additiveBActionLength C x - T := by ring
    rw [hr, hrval, hsum]
    ring
  have hb : fivePieceLastArguments C c T w A Kl.transfer Kc.transfer Kr.transfer x =
      segmentPoint C x 0 (additiveBActionLength C x - T) T := by
    unfold fivePieceLastArguments
    rw [hrout]
    exact segmentStatePoint_original C x 0 (additiveBActionLength C x - T) T
  exact ⟨hright, by simpa only [Set.mem_preimage, hb] using hBad⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
