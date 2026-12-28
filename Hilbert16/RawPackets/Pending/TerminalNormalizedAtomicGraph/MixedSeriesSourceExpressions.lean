import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesStripExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSmallExponential
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Finite same-source arguments with an independent incoming state expression -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  (N : MixedChargeNormalization S)

def mixedSeriesStateExpressions {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (ι : Fin a ↪ Fin D) (v A : ℝ) (z : TerminalExpression P) :
    Fin (MixedIntegerArity S) → TerminalExpression P :=
  layerExpressionPack (.add (liftCallFreeTerminal P ι (mixedIntegerClockExpression C N)) (.constant (-(2*A))))
    (fun j => liftCallFreeTerminal P ι (if 0 < S.left.intercept j then
      .mul (mixedLeftExpression C j) (.constant (Real.exp (-(N.left.weight j : ℝ)*A))) else .constant 0))
    (fun j => liftCallFreeTerminal P ι (if 0 < S.right.intercept j then
      .mul (mixedRightExpression C j) (.constant (Real.exp (-(N.right.weight j : ℝ)*A))) else .constant 0))
    (.add z (.constant (-v)))
    (fun j => liftCallFreeTerminal P ι (mixedIntegerParameterExpressions C N A j))

/-- All independent profile and ordinary coefficient copies accompany
any supplied incoming state; no original solution occurs in the formula.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixedSeriesStateExpressions_eval {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (ι : Fin a ↪ Fin D) {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)}
    (R : MixedBoundedWFieldRoom S v ξ) (A : ℝ) (z : TerminalExpression P) (x : Space D) :
    (fun j => (mixedSeriesStateExpressions C N P ι v A z j).eval x) =
      mixedIntegerStateArguments C R N A (fun j => x (ι j)) (z.eval x) := by
  rw [mixedSeriesStateExpressions,layerExpressionPack_eval]
  simp only [TerminalExpression.eval,liftCallFreeTerminal_eval,mixedIntegerClockExpression_eval]
  have he : (fun j => (if 0 < S.left.intercept j then
      TerminalExpression.mul (mixedLeftExpression C j)
        (.constant (Real.exp (-(N.left.weight j : ℝ)*A))) else .constant 0).eval (fun j => x (ι j))) =
      layerProfiles N.left A 1 (mixedPositiveAmplitudes S.left (C.layout (fun j => x (ι j))).2.2.1) := by
    ext j
    by_cases hp : 0 < S.left.intercept j <;>
      simp only [hp,ite_true,ite_false,TerminalExpression.eval,mixedLeftExpression_eval,
        layerProfiles,mixedPositiveAmplitudes,mul_one,zero_mul]
  have hh : (fun j => (if 0 < S.right.intercept j then
      TerminalExpression.mul (mixedRightExpression C j)
        (.constant (Real.exp (-(N.right.weight j : ℝ)*A))) else .constant 0).eval (fun j => x (ι j))) =
      layerProfiles N.right A 1 (mixedPositiveAmplitudes S.right (C.layout (fun j => x (ι j))).2.2.2.1) := by
    ext j
    by_cases hp : 0 < S.right.intercept j <;>
      simp only [hp,ite_true,ite_false,TerminalExpression.eval,mixedRightExpression_eval,
        layerProfiles,mixedPositiveAmplitudes,mul_one,zero_mul]
  rw [he,hh,mixedIntegerParameterExpressions_eval]
  simp only [mixedIntegerStateArguments,sub_eq_add_neg]

theorem mixedSeriesStateExpressions_regular {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (ι : Fin a ↪ Fin D) (v A : ℝ) (z : TerminalExpression P) (x : Space D)
    (hq : N.clock (C.layout (fun j => x (ι j))).1 ≠ 0) (hz : z.RegularAt x) :
    ∀ j, (mixedSeriesStateExpressions C N P ι v A z j).RegularAt x := by
  apply layerExpressionPack_regular
  · exact ⟨(liftCallFreeTerminal_regular _ _ _ _).mpr ⟨trivial,terminalLinearExpression_regular _ _⟩,trivial⟩
  · intro j
    apply (liftCallFreeTerminal_regular _ _ _ _).mpr
    split_ifs <;> first | exact ⟨terminalLinearExpression_regular _ _,trivial⟩ | trivial
  · intro j
    apply (liftCallFreeTerminal_regular _ _ _ _).mpr
    split_ifs <;> first | exact ⟨terminalLinearExpression_regular _ _,trivial⟩ | trivial
  · exact ⟨hz,trivial⟩
  · intro j
    exact (liftCallFreeTerminal_regular _ _ _ _).mpr (mixedIntegerParameterExpressions_regular C N A _ hq j)

def mixedSeriesSourceExpressions {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (ι : Fin a ↪ Fin D) (v A : ℝ) (L : BoundedAnalyticOperation a) :
    Fin (MixedIntegerArity S) → TerminalExpression P :=
  mixedSeriesStateExpressions C N P ι v A (mixedSeriesFirstValueExpression C N P ι A L)

theorem mixedSeriesSourceExpressions_eval {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (ι : Fin a ↪ Fin D) {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)}
    (R : MixedBoundedWFieldRoom S v ξ) (A : ℝ) (L : BoundedAnalyticOperation a) (x : Space D)
    (hL : (C.layout (fun j => x (ι j))).1 ≠ 0) :
    (fun j => (mixedSeriesSourceExpressions C N P ι v A L j).eval x) =
      mixedIntegerSeriesArguments C R N A L (fun j => x (ι j)) := by
  rw [mixedSeriesSourceExpressions,mixedSeriesStateExpressions_eval C N P ι R A _ x,
    mixedSeriesFirstValueExpression_eval C N P ι A L x hL]
  rfl

end Hilbert16.RawPackets
