import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ClockAnalytic
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CutLogTail
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # The positive clocks retained by the action cut graph

The old clocks, physical cuts and new central action endpoint are kept
as literal positive quantities on the original independent open base.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def cutClockValues (k : ℕ) (T : ℝ) (x : Space a) : Space 7 :=
  ![(C.layout x).1, (C.layout x).2.1, additiveBActionPoint C x T,
    additiveBActionPoint C x (additiveBActionLength C x / k),
    additiveBActionPoint C x (additiveBActionLength C x - T),
    additiveBActionPoint C x (additiveBActionLength C x),
    additiveBActionPoint C x T + additiveBActionLength C x / k - T]

theorem cutClockValues_positive {k : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Space a} (hx : x ∈ cutDomain C k T) (j : Fin 7) : 0 < cutClockValues C k T x j := by
  have hm := additiveB_admitted_action_ratio C hx.1
  have hQ : 0 < (C.layout x).2.1 := by
    have h := ((C.admitted _).mp hx.1).2.1
    change 4 * (C.layout x).1 < (C.layout x).2.1 at h
    linarith only [h, hm.1]
  have hw (j : Fin 4) := action_point_positive C hx.1 (cutActions_positive C hT hx j).le
  fin_cases j
  · exact hm.1
  · exact hQ
  · exact hw 0
  · exact hw 1
  · exact hw 2
  · exact hw 3
  · change 0 < additiveBActionPoint C x T + additiveBActionLength C x / k - T
    have hp : 0 < additiveBActionPoint C x T := hw 0
    linarith only [hp, hx.2.1]

theorem cutLogBranch_clock (k : ℕ) (T : ℝ) (x : Space a) (j : Fin 7) :
    cutLogBranch C k T x j = Real.log (cutClockValues C k T x j) := by
  fin_cases j <;> rfl

def cutLogLift (k : ℕ) (T : ℝ) (x : Space a) : Space (a + 7) :=
  Fin.append x (cutLogBranch C k T x)

theorem cutLogLift_first (k : ℕ) (T : ℝ) (x : Space a) :
    firstBlockCLM a 7 (cutLogLift C k T x) = x := by
  ext j
  simp [cutLogLift, firstBlockCLM]

theorem cutLogLift_clock (k : ℕ) (T : ℝ) (x : Space a) (j : Fin 7) :
    cutLogLift C k T x (j.natAdd a) = Real.log (cutClockValues C k T x j) := by
  rw [cutLogLift, Fin.append_right, cutLogBranch_clock]

end Hilbert16.RawPackets.AdditiveBActionNormalization
