import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.PowerAnnuli.PowerProfileBounds
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Admission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.MultiplicativeProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.OpenCentralTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SlowScale
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalAnnuli.LayerCoordinates
/-! # Independent state inputs for the five additive pieces

All original scalar and signed-profile coordinates are retained. The state
slot is a separate argument, ready for the preceding passage output.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.PowerAnnuli Hilbert16.TerminalModels Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

/-- An original segment's independent arguments with a separate input state. -/
def segmentStatePoint (x : Space a) (reference s h z : ℝ) : Space (segmentCount S) :=
  let (q, Q, δ, χ, e, d, _, η) := C.layout x
  let v₀ := additiveBActionPoint C x s
  let v₁ := additiveBActionPoint C x (s + h)
  let χ' := fun i => if S.slow.exponent i < 0 then slowProfiles S.slow q Q v₀ χ i
    else slowProfiles S.slow q Q v₁ χ i
  (layerEquiv _ _ _).symm (h, additiveLeftProfiles S.left S.leftPower q δ v₀ e,
    additiveRightProfiles S.right S.rightPower q Q δ v₁ d, z - reference,
    normalCenter S χ' η (δ / (v₀ / q)) (h / v₀))

/-- Substituting the original input state gives the exact full native tuple. -/
theorem segmentStatePoint_original (x : Space a) (reference s h : ℝ) :
    segmentStatePoint C x reference s h (additiveBActionState C x s) =
      segmentPoint C x reference s h := rfl

/-- The central source arguments with a separate, untranslated input state. -/
def multiplicativeStateArgument (c : ℝ) (x : Space a) (z : ℝ) : Space (bDim S) :=
  (additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension).symm
    (c * (C.layout x).1, (C.layout x).2.1 / c, (C.layout x).2.2.1 / c,
      multiplicativeSlow S.slow c (C.layout x).2.2.2.1,
      multiplicativeLeft S.left S.leftPower (C.layout x).1 (C.layout x).2.2.1 c
        (C.layout x).2.2.2.2.1,
      multiplicativeRight S.right S.rightPower (C.layout x).1 (C.layout x).2.1
        (C.layout x).2.2.1 c (C.layout x).2.2.2.2.2.1,
      z, (C.layout x).2.2.2.2.2.2.2)

/-- The old central input is one specialization of the independent state slot. -/
theorem multiplicativeStateArgument_original (c : ℝ) (x : Space a) :
    multiplicativeStateArgument C c x (additiveBActionState C x
      (multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c)) =
      multiplicativeArgument (S := S) C c x := rfl

end Hilbert16.RawPackets.AdditiveBActionNormalization
