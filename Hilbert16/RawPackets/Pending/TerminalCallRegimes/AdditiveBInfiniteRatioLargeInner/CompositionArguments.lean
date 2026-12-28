import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ActualMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ArgumentAnalytic
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.StateArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # Five successive independent additive passage arguments

The first ordinary operation, two side kernels and central additive kernel
supply successive input states. All other coordinates retain the original
independent variables and the exact action cuts.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.PowerAnnuli Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def fivePieceFirstArguments (T : ℝ) (x : Space a) : Space (segmentCount S) :=
  segmentStatePoint C x 0 0 T (C.layout x).2.2.2.2.2.2.1

def fivePieceLeftArguments (c T w : ℝ) (A : BoundedAnalyticOperation (segmentCount S))
    (x : Space a) : Space (segmentCount S) :=
  segmentStatePoint C x w T
    (multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c - T)
    (A.value (fivePieceFirstArguments C T x))

def fivePieceCentralArguments (c T w : ℝ) (A : BoundedAnalyticOperation (segmentCount S))
    (F : Space (segmentCount S) → ℝ) (x : Space a) : Space (bDim S) :=
  multiplicativeStateArgument C c x (w + F (fivePieceLeftArguments C c T w A x))

def fivePieceRightArguments (c T w : ℝ) (A : BoundedAnalyticOperation (segmentCount S))
    (F : Space (segmentCount S) → ℝ) (G : Space (bDim S) → ℝ)
    (x : Space a) : Space (segmentCount S) :=
  let r := multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c
  segmentStatePoint C x w r (additiveBActionLength C x - T - r)
    (G (fivePieceCentralArguments C c T w A F x))

def fivePieceLastArguments (c T w : ℝ) (A : BoundedAnalyticOperation (segmentCount S))
    (F : Space (segmentCount S) → ℝ) (G : Space (bDim S) → ℝ)
    (H : Space (segmentCount S) → ℝ) (x : Space a) : Space (segmentCount S) :=
  segmentStatePoint C x 0 (additiveBActionLength C x - T) T
    (w + H (fivePieceRightArguments C c T w A F G x))

def fivePieceTransfer (c T w : ℝ) (A B : BoundedAnalyticOperation (segmentCount S))
    (F : Space (segmentCount S) → ℝ) (G : Space (bDim S) → ℝ)
    (H : Space (segmentCount S) → ℝ) (x : Space a) : ℝ :=
  B.value (fivePieceLastArguments C c T w A F G H x)

/-- Strict cut order leaves room for each of the five pieces. -/
def fivePieceClockDomain (c T : ℝ) : Set (Space a) :=
  {x | x ∈ K.domain ∧ T < multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c ∧
    multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c <
      multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c ∧
    multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c <
      additiveBActionLength C x - T}

theorem multiplicativeLeftCut_analytic (c : ℝ) (x : Space a) :
    AnalyticAt ℝ (fun y => multiplicativeLeftCut (C.layout y).1 (C.layout y).2.2.1 c) x :=
  ((analyticAt_const.mul ((innerMap C).analyticAt x)).sub ((innerMap C).analyticAt x)).add
    ((((deltaMap C).analyticAt x).mul ((innerMap C).analyticAt x)).mul analyticAt_const)

theorem multiplicativeRightCut_analytic (c : ℝ) (x : Space a) :
    AnalyticAt ℝ (fun y => multiplicativeRightCut (C.layout y).1 (C.layout y).2.1
      (C.layout y).2.2.1 c) x :=
  ((((outerMap C).analyticAt x).div_const (c := c)).add
    ((((deltaMap C).analyticAt x).mul ((innerMap C).analyticAt x)).mul analyticAt_const)).sub
      ((innerMap C).analyticAt x)

theorem largeInnerActionLength_analytic (x : Space a) : AnalyticAt ℝ (additiveBActionLength C) x :=
  ((outerMap C).analyticAt x).sub ((innerMap C).analyticAt x)

theorem fivePieceClockDomain_open (c T : ℝ) : IsOpen (fivePieceClockDomain C c T) := by
  have hl : Continuous (fun y => multiplicativeLeftCut (C.layout y).1 (C.layout y).2.2.1 c) :=
    continuous_iff_continuousAt.mpr fun y => (multiplicativeLeftCut_analytic C c y).continuousAt
  have hr : Continuous (fun y => multiplicativeRightCut (C.layout y).1 (C.layout y).2.1
      (C.layout y).2.2.1 c) :=
    continuous_iff_continuousAt.mpr fun y => (multiplicativeRightCut_analytic C c y).continuousAt
  have hL : Continuous (additiveBActionLength C) :=
    continuous_iff_continuousAt.mpr fun y => (largeInnerActionLength_analytic C y).continuousAt
  exact K.domain_open.inter ((isOpen_lt continuous_const hl).inter
    ((isOpen_lt hl hr).inter (isOpen_lt hr (hL.sub continuous_const))))

/-- The first operation's arguments retain the actual old input state. -/
theorem fivePieceFirstArguments_original (T : ℝ) {x : Space a} (hx : x ∈ K.domain) :
    fivePieceFirstArguments C T x = segmentPoint C x 0 0 T := by
  rw [fivePieceFirstArguments, ← original_action_input C hx]
  exact segmentStatePoint_original C x 0 0 T

end Hilbert16.RawPackets.AdditiveBActionNormalization
