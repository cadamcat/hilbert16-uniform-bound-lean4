import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSmallExponential
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripProfiles
/-! # Finite affine exponential formulas for reanchored mixed profiles -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  (N : MixedChargeNormalization S)

def mixedOppositeProfileExpression (A : ℝ) (R : MixedRateList) (j : Fin R.count)
    (e : CallFreeTerminalExpression a) : CallFreeTerminalExpression a :=
  .mul e (.mul
    (terminalLinearExponential ((R.intercept j : ℝ)*A*(N.scale : ℝ))
      ((-(R.intercept j : ℝ)) • mixedLengthLinear C + (-(R.slope j : ℝ)) • mixedSecondClockLinear C))
    (terminalSmallExp (R.slope j : ℝ) (mixedCutClockProductExpression C N A)))

/-- The only unbounded exponential has a fixed affine clock exponent.
The cut correction is evaluated at the bounded argument δW, independently
of the amplitude and coefficient copies.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem mixedOppositeProfileExpression_eval (A : ℝ) (R : MixedRateList) (j : Fin R.count)
    (e : CallFreeTerminalExpression a) (x : Space a) (hL : (C.layout x).1 ≠ 0) :
    (mixedOppositeProfileExpression C N A R j e).eval x =
      e.eval x * Real.exp (-((R.intercept j : ℝ)*(C.layout x).1 +
        (R.slope j : ℝ)*(C.layout x).2.1)*(1-A/N.clock (C.layout x).1)) := by
  simp only [mixedOppositeProfileExpression,TerminalExpression.eval,terminalLinearExponential_eval,
    terminalSmallExp_eval,mixedCutClockProductExpression_eval,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  change e.eval x * (Real.exp ((R.intercept j : ℝ)*A*(N.scale : ℝ) +
    (-(R.intercept j : ℝ)*(C.layout x).1 + -(R.slope j : ℝ)*(C.layout x).2.1)) *
      Real.exp ((R.slope j : ℝ)*((A/N.clock (C.layout x).1)*(C.layout x).2.1))) = _
  rw [← Real.exp_add]
  congr 2
  linear_combination -(R.intercept j : ℝ)*N.strip_length A (C.layout x).1 hL

theorem mixedOppositeProfileExpression_regular (A : ℝ) (R : MixedRateList) (j : Fin R.count)
    (e : CallFreeTerminalExpression a) (x : Space a) (he : e.RegularAt x)
    (hq : N.clock (C.layout x).1 ≠ 0)
    (hsmall : |(A/N.clock (C.layout x).1)*(C.layout x).2.1| < 1) :
    (mixedOppositeProfileExpression C N A R j e).RegularAt x := by
  refine ⟨he,trivial,terminalSmallExp_regular _ _ _
    (mixedCutClockProductExpression_regular C N A x hq) ?_⟩
  rwa [mixedCutClockProductExpression_eval]

def mixedLeftOppositeExpression (A : ℝ) (j : Fin S.left.count) : CallFreeTerminalExpression a :=
  mixedOppositeProfileExpression C N A S.left j (mixedLeftExpression C j)
def mixedRightOppositeExpression (A : ℝ) (j : Fin S.right.count) : CallFreeTerminalExpression a :=
  mixedOppositeProfileExpression C N A S.right j (mixedRightExpression C j)

theorem mixedLeftOppositeExpression_eval (A : ℝ) (j : Fin S.left.count) (x : Space a)
    (hL : (C.layout x).1 ≠ 0) :
    (mixedLeftOppositeExpression C N A j).eval x =
      mixedProfiles S.left (C.layout x).1 (C.layout x).2.1
        (1-A/N.clock (C.layout x).1) (C.layout x).2.2.1 j := by
  rw [mixedLeftOppositeExpression,mixedOppositeProfileExpression_eval C N A _ _ _ x hL,
    mixedLeftExpression_eval,mixedProfiles_eq_finite _ _ _ _ _ hL]
  rfl
theorem mixedRightOppositeExpression_eval (A : ℝ) (j : Fin S.right.count) (x : Space a)
    (hL : (C.layout x).1 ≠ 0) :
    (mixedRightOppositeExpression C N A j).eval x =
      mixedProfiles S.right (C.layout x).1 (C.layout x).2.1
        (1-A/N.clock (C.layout x).1) (C.layout x).2.2.2.1 j := by
  rw [mixedRightOppositeExpression,mixedOppositeProfileExpression_eval C N A _ _ _ x hL,
    mixedRightExpression_eval,mixedProfiles_eq_finite _ _ _ _ _ hL]
  rfl

end Hilbert16.RawPackets
