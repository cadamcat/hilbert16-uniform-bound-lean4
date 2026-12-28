import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ComposedSegmentExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.CutCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.MiddleExpressionGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OpenSegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentEvaluation
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # The final ordinary transfer after the actual normalized middle call

The internal state is exactly the preceding primitive transfer translated
back to the original state coordinate. Source: 10-terminal.tex:936–945;
11-counting.tex:742–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (δ M : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) (T reference : ℝ)
  {χ : Space S.slow.count} {η : Space S.ordinaryDimension} {δ₀ : ℝ}
  {R : SegmentFieldRoom S reference χ η δ₀ M} (Q : SegmentKernel R)

def middleStateExpression : TerminalExpression (fun _ : Fin 1 => embeddedSegmentCall (a := a) Q) :=
  .add (.primitive 0 []) (.constant reference)

def rightArgumentExpressions : Fin (segmentCount S) →
    TerminalExpression (fun _ : Fin 1 => embeddedSegmentCall (a := a) Q) :=
  segmentComposedExpressions C δ M hδ hM _ (Fin.castAddEmb (segmentCount S)) T 0 2
    (middleStateExpression (a := a) (M := M) (reference := reference) (Q := Q))

def composedTransferExpression (rightOp : BoundedAnalyticOperation (segmentCount S)) :
    TerminalExpression (fun _ : Fin 1 => embeddedSegmentCall (a := a) Q) :=
  .analytic _ rightOp (rightArgumentExpressions C δ M hδ hM T reference Q)

theorem middleStateExpression_eval
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    {x : Space a} (hx : x ∈ K.domain) (hT : 0 ≤ T)
    (hL : 2 * T ≤ additiveBActionLength C x)
    {y : Space (segmentCount S)}
    (hy : y = segmentPoint C x reference T (additiveBActionLength C x - 2 * T))
    (had : y ∈ Q.room.domain) :
    (middleStateExpression (a := a) (M := M) (reference := reference) (Q := Q)).eval (Fin.append x y) =
      additiveBActionState C x (additiveBActionLength C x - T) := by
  change Q.room.kernel.transfer ((embeddedSegmentCall (a := a) Q).arguments (Fin.append x y)) + reference = _
  rw [embeddedSegmentCall_arguments, hy]
  have ht := original_segment_open_transfer C R workingRoom hx Q hT (by linarith only [hL])
    (by linarith only [hT]) (hy ▸ had)
  rw [ht]
  have hc : T + (additiveBActionLength C x - 2 * T) = additiveBActionLength C x - T := by ring
  rw [hc]
  ring

theorem rightArgumentExpressions_eval
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    {x : Space a} (hx : x ∈ K.domain) (hT : 0 ≤ T)
    (hL : 2 * T ≤ additiveBActionLength C x)
    {y : Space (segmentCount S)}
    (hy : y = segmentPoint C x reference T (additiveBActionLength C x - 2 * T))
    (had : y ∈ Q.room.domain) :
    (fun k => (rightArgumentExpressions C δ M hδ hM T reference Q k).eval (Fin.append x y)) =
      segmentPoint C x 0 (additiveBActionLength C x - T) T := by
  unfold rightArgumentExpressions
  rw [segmentComposedExpressions_eval]
  simp only [Fin.castAddEmb_apply, Fin.append_left]
  have hi := middleStateExpression_eval (C := C) (M := M) (T := T) (reference := reference) (Q := Q) workingRoom hx hT hL hy had
  have he := segmentFreeExpressions_eval C δ M hδ hM T 0 2
    (.constant ((middleStateExpression (a := a) (M := M) (reference := reference) (Q := Q)).eval (Fin.append x y))) hx hT hL
    (by simpa [TerminalExpression.eval, cutAction] using hi)
  simpa [cutAction, segmentLength] using he

end Hilbert16.RawPackets.AdditiveBActionNormalization
