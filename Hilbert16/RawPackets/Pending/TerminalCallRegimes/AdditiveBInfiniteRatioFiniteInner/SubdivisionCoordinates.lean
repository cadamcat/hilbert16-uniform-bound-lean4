import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ClockAnalytic
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CutLogExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LogClockValues
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LogScalarExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Fixed action fractions and their finite exponential shifts

One fixed fraction and two fixed endpoint strips give four successive
pieces. Every decay exponent is affine in the original action length.
Source: 10-terminal.tex:890–945; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs

def subdivisionAction (k : ℕ) (T L : ℝ) : Space 5 := ![0, T, L / k, L - T, L]
def subdivisionConstant (T : ℝ) : Space 5 := ![0, T, 0, -T, 0]
def subdivisionCoefficient (k : ℕ) : Space 5 := ![0, 0, (k : ℝ)⁻¹, 1, 1]
def subdivisionClock : Fin 5 → Fin 7 := ![0, 2, 3, 4, 5]
def subdivisionLength (k : ℕ) (T L : ℝ) (j : Fin 4) : ℝ :=
  subdivisionAction k T L j.succ - subdivisionAction k T L j.castSucc

theorem subdivisionAction_affine (k : ℕ) (T L : ℝ) (j : Fin 5) :
    subdivisionAction k T L j = subdivisionConstant T j + subdivisionCoefficient k j * L := by
  fin_cases j <;> simp [subdivisionAction, subdivisionConstant, subdivisionCoefficient, div_eq_mul_inv] <;> ring

theorem subdivision_end (k : ℕ) (T L : ℝ) (j : Fin 4) :
    subdivisionAction k T L j.castSucc + subdivisionLength k T L j = subdivisionAction k T L j.succ := by
  simp [subdivisionLength]

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

theorem subdivisionClock_value {k : ℕ} {T : ℝ} {x : Space a} (hx : x ∈ K.domain) (j : Fin 5) :
    cutClockValues C k T x (subdivisionClock j) =
      additiveBActionPoint C x (subdivisionAction k T (additiveBActionLength C x) j) := by
  fin_cases j
  · exact (action_point_zero C hx).symm
  · rfl
  · rfl
  · rfl
  · rfl

theorem subdivisionAction_nonneg {k : ℕ} {T : ℝ} (hT : 0 < T)
    {x : Space a} (hx : x ∈ cutDomain C k T) (j : Fin 5) :
    0 ≤ subdivisionAction k T (additiveBActionLength C x) j := by
  fin_cases j
  · exact le_rfl
  · exact (cutActions_positive C hT hx 0).le
  · exact (cutActions_positive C hT hx 1).le
  · exact (cutActions_positive C hT hx 2).le
  · exact (cutActions_positive C hT hx 3).le

def subdivisionActionExpression (k : ℕ) (T : ℝ) (j : Fin 5) : CallFreeTerminalExpression (a + 7) :=
  .add (.constant (subdivisionConstant T j))
    (.mul (.constant (subdivisionCoefficient k j)) (cutLogOldExpression (outerMap C - innerMap C)))

def subdivisionLengthExpression (k : ℕ) (T : ℝ) (j : Fin 4) : CallFreeTerminalExpression (a + 7) :=
  .add (subdivisionActionExpression C k T j.succ)
    (.mul (.constant (-1)) (subdivisionActionExpression C k T j.castSucc))

def subdivisionDecayExpression (k : ℕ) (T : ℝ) (j : Fin 5) (r : ℝ) : CallFreeTerminalExpression (a + 7) :=
  linearExponential (r * subdivisionConstant T j)
    ((r * subdivisionCoefficient k j) • ((outerMap C - innerMap C).comp (firstBlockCLM a 7)))

def subdivisionTailExpression (k : ℕ) (T : ℝ) (j : Fin 5) (r : ℝ) : CallFreeTerminalExpression (a + 7) :=
  linearExponential (-r * subdivisionConstant T j)
    ((r * (1 - subdivisionCoefficient k j)) • ((outerMap C - innerMap C).comp (firstBlockCLM a 7)))

theorem subdivisionActionExpression_regular (k : ℕ) (T : ℝ) (j : Fin 5) (z : Space (a + 7)) :
    (subdivisionActionExpression C k T j).RegularAt z :=
  ⟨trivial, trivial, terminalLinearExpression_regular _ _⟩

theorem subdivisionLengthExpression_regular (k : ℕ) (T : ℝ) (j : Fin 4) (z : Space (a + 7)) :
    (subdivisionLengthExpression C k T j).RegularAt z :=
  ⟨subdivisionActionExpression_regular C k T _ z, trivial, subdivisionActionExpression_regular C k T _ z⟩

theorem subdivisionActionExpression_value (k : ℕ) (T : ℝ) (x : Space a) (j : Fin 5) :
    (subdivisionActionExpression C k T j).eval (cutLogLift C k T x) =
      subdivisionAction k T (additiveBActionLength C x) j := by
  rw [subdivisionAction_affine]
  simp [subdivisionActionExpression, TerminalExpression.eval, cutLogOldExpression_eval,
    cutLogLift_first, innerMap, outerMap, firstMap, restMap, additiveBActionLength]

theorem subdivisionLengthExpression_value (k : ℕ) (T : ℝ) (x : Space a) (j : Fin 4) :
    (subdivisionLengthExpression C k T j).eval (cutLogLift C k T x) =
      subdivisionLength k T (additiveBActionLength C x) j := by
  simp [subdivisionLengthExpression, TerminalExpression.eval, subdivisionActionExpression_value,
    subdivisionLength, sub_eq_add_neg]

theorem subdivisionDecayExpression_value (k : ℕ) (T : ℝ) (x : Space a) (j : Fin 5) (r : ℝ) :
    (subdivisionDecayExpression C k T j r).eval (cutLogLift C k T x) =
      Real.exp (r * subdivisionAction k T (additiveBActionLength C x) j) := by
  rw [subdivisionDecayExpression, linearExponential_eval, subdivisionAction_affine]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, cutLogLift_first,
    ContinuousLinearMap.sub_apply, smul_eq_mul]
  change Real.exp (_ + _ * ((C.layout x).2.1 - (C.layout x).1)) = _
  congr 1
  unfold additiveBActionLength
  ring

theorem subdivisionTailExpression_value (k : ℕ) (T : ℝ) (x : Space a) (j : Fin 5) (r : ℝ) :
    (subdivisionTailExpression C k T j r).eval (cutLogLift C k T x) =
      Real.exp (r * (additiveBActionLength C x - subdivisionAction k T (additiveBActionLength C x) j)) := by
  rw [subdivisionTailExpression, linearExponential_eval, subdivisionAction_affine]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, cutLogLift_first,
    ContinuousLinearMap.sub_apply, smul_eq_mul]
  change Real.exp (_ + _ * ((C.layout x).2.1 - (C.layout x).1)) = _
  congr 1
  unfold additiveBActionLength
  ring

end Hilbert16.RawPackets.AdditiveBActionNormalization
