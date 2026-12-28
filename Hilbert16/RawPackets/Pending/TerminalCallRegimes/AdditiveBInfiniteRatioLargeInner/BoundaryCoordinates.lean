import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ClockBranch
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ClockGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Endpoints
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # Scalar coordinates of the five action pieces

The two moving cuts are independent added coordinates. Their physical
points and the fixed endpoint strips retain their original logarithms.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def largeInnerGraphLift (c T : ℝ) (x : Space a) : Space (a + 8) :=
  Fin.append x (largeInnerClockBranch C c T x)

theorem largeInnerGraphLift_first (c T : ℝ) (x : Space a) :
    firstBlockCLM a 8 (largeInnerGraphLift C c T x) = x := by
  simp [largeInnerGraphLift, firstBlockCLM]

def largeInnerLogValues (c T : ℝ) (x : Space a) : Space 6 :=
  ![(C.layout x).1, (C.layout x).2.1, additiveBActionPoint C x T,
    additiveBActionPoint C x (largeInnerClockCuts C c x 1),
    additiveBActionPoint C x (additiveBActionLength C x - T),
    additiveBActionPoint C x (additiveBActionLength C x)]

theorem largeInnerGraphLift_log (c T : ℝ) (x : Space a) (j : Fin 6) :
    largeInnerGraphLift C c T x ((j.natAdd 2).natAdd a) =
      Real.log (largeInnerLogValues C c T x j) := by
  simp only [largeInnerGraphLift, Fin.append_right]
  fin_cases j <;> rfl

theorem largeInnerLogValues_positive {c T : ℝ} (hT : 0 < T)
    {x : Space a} (hx : x ∈ fivePieceClockDomain C c T) (j : Fin 6) :
    0 < largeInnerLogValues C c T x j := by
  have hm := additiveB_admitted_action_ratio C hx.1
  have hQ : 0 < (C.layout x).2.1 := by
    have hb := (lt_div_iff₀ hm.1).mp hm.2.2
    linarith only [hb, hm.1]
  fin_cases j
  · exact hm.1
  · exact hQ
  · exact action_point_positive C hx.1 (largeInnerClockActions_positive C hT hx 0).le
  · exact action_point_positive C hx.1 (largeInnerClockActions_positive C hT hx 1).le
  · exact action_point_positive C hx.1 (largeInnerClockActions_positive C hT hx 2).le
  · exact action_point_positive C hx.1 (largeInnerClockActions_positive C hT hx 3).le

def largeInnerBoundary (c T : ℝ) (x : Space a) : Space 6 :=
  ![0, T, largeInnerClockCuts C c x 0, largeInnerClockCuts C c x 1,
    additiveBActionLength C x - T, additiveBActionLength C x]

def largeInnerBoundaryConstant (T : ℝ) : Space 6 := ![0, T, 0, 0, -T, 0]

def largeInnerBoundaryLinear : Fin 6 → Space (a + 8) →L[ℝ] ℝ :=
  ![0, 0, ContinuousLinearMap.proj ((0 : Fin 8).natAdd a),
    ContinuousLinearMap.proj ((1 : Fin 8).natAdd a),
    (outerMap C - innerMap C).comp (firstBlockCLM a 8),
    (outerMap C - innerMap C).comp (firstBlockCLM a 8)]

theorem largeInnerBoundary_affine (c T : ℝ) (x : Space a) (j : Fin 6) :
    largeInnerBoundary C c T x j = largeInnerBoundaryConstant T j +
      largeInnerBoundaryLinear C j (largeInnerGraphLift C c T x) := by
  fin_cases j <;> simp [largeInnerBoundary, largeInnerBoundaryConstant,
    largeInnerBoundaryLinear, largeInnerGraphLift, largeInnerClockBranch,
    largeInnerGraphLift_first, firstBlockCLM, innerMap, outerMap, firstMap, restMap,
    additiveBActionLength] <;> ring

theorem largeInnerBoundary_nonneg {c T : ℝ} (hT : 0 < T)
    {x : Space a} (hx : x ∈ fivePieceClockDomain C c T) (j : Fin 6) :
    0 ≤ largeInnerBoundary C c T x j := by
  fin_cases j
  · exact le_rfl
  · exact hT.le
  · exact (hT.trans hx.2.1).le
  · exact (largeInnerClockActions_positive C hT hx 1).le
  · exact (largeInnerClockActions_positive C hT hx 2).le
  · exact (largeInnerClockActions_positive C hT hx 3).le

def largeInnerBoundaryLogSlot : Fin 6 → Fin 6 := ![0, 2, 0, 3, 4, 5]
def largeInnerBoundaryLogConstant (c : ℝ) : Space 6 := ![0, 0, Real.log c, 0, 0, 0]

theorem largeInnerBoundary_log {c T : ℝ} (hc : 1 < c)
    {x : Space a} (hx : x ∈ fivePieceClockDomain C c T) (j : Fin 6) :
    Real.log (additiveBActionPoint C x (largeInnerBoundary C c T x j)) =
      largeInnerBoundaryLogConstant c j + Real.log
        (largeInnerLogValues C c T x (largeInnerBoundaryLogSlot j)) := by
  fin_cases j
  · simpa [largeInnerBoundaryLogConstant, largeInnerLogValues, largeInnerBoundaryLogSlot,
      largeInnerBoundary] using congrArg Real.log (action_point_zero C hx.1)
  · simp [largeInnerBoundary, largeInnerBoundaryLogSlot, largeInnerLogValues,
      largeInnerBoundaryLogConstant]
  · change Real.log (additiveBActionPoint C x
      (multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c)) =
      Real.log c + Real.log (C.layout x).1
    rw [multiplicative_left_point C hx.1 c hc,
      Real.log_mul (zero_lt_one.trans hc).ne' (additiveB_admitted_action_ratio C hx.1).1.ne']
  all_goals simp [largeInnerBoundary, largeInnerBoundaryLogSlot, largeInnerLogValues,
    largeInnerBoundaryLogConstant]

def largeInnerPieceLength (c T : ℝ) (x : Space a) (j : Fin 5) : ℝ :=
  largeInnerBoundary C c T x j.succ - largeInnerBoundary C c T x j.castSucc

theorem largeInnerBoundary_end (c T : ℝ) (x : Space a) (j : Fin 5) :
    largeInnerBoundary C c T x j.castSucc + largeInnerPieceLength C c T x j =
      largeInnerBoundary C c T x j.succ := by
  simp [largeInnerPieceLength]

end Hilbert16.RawPackets.AdditiveBActionNormalization
