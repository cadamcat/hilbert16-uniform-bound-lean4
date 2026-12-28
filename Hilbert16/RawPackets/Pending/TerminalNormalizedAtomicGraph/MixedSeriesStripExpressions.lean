import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LinearArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Finite strip formulas in the original independent coordinate layout -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  (N : MixedChargeNormalization S)

/-- Decode a finite strip tuple to the original layout, allowing any
independent incoming state expression and coordinate embedding.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
def mixedSeriesStripExpressions {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (ι : Fin a ↪ Fin D) (A : ℝ) (left : Bool) (z : TerminalExpression P)
    (j : Fin a) : TerminalExpression P :=
  terminalLinearCombination ((ContinuousLinearMap.proj j).comp
    (C.layout.symm.toContinuousLinearMap.comp
      (mixedEquiv S.left.count S.right.count S.ordinaryDimension).toContinuousLinearMap))
    (mixedStripExpressions C N P ι A left z)

theorem mixedSeriesStripExpressions_regular {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (ι : Fin a ↪ Fin D) (A : ℝ) (left : Bool) (z : TerminalExpression P) (x : Space D)
    (hq : N.clock (C.layout (fun j => x (ι j))).1 ≠ 0)
    (hsmall : |(A/N.clock (C.layout (fun j => x (ι j))).1)*(C.layout (fun j => x (ι j))).2.1| < 1)
    (hz : z.RegularAt x) : ∀ j, (mixedSeriesStripExpressions C N P ι A left z j).RegularAt x :=
  fun _ => terminalLinearCombination_regular _ _ x
    (mixedStripExpressions_regular C N P ι A left z x hq hsmall hz)

theorem mixedSeriesStripExpressions_eval {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (ι : Fin a ↪ Fin D) (A : ℝ) (left : Bool) (z : TerminalExpression P) (x : Space D)
    (hL : (C.layout (fun j => x (ι j))).1 ≠ 0) :
    (fun j => (mixedSeriesStripExpressions C N P ι A left z j).eval x) =
      mixedEndpointArguments C (A/N.clock (C.layout (fun j => x (ι j))).1) left
        (fun j => x (ι j)) (z.eval x) := by
  have hp : (fun j => (mixedStripExpressions C N P ι A left z j).eval x) =
      (mixedEquiv _ _ _).symm (mixedFiniteEndpointParameters S
        (C.layout (fun j => x (ι j))) (A/N.clock (C.layout (fun j => x (ι j))).1) left (z.eval x)) := by
    rw [mixedStripExpressions_eval C N P ι A left z x hL]
    unfold mixedStripStateArguments mixedFiniteEndpointParameters
    rw [← N.strip_length A _ hL]
    cases left <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,mixedProfiles_eq_finite _ _ _ _ _ hL]
    all_goals congr 1 <;> ext k <;> simp [mixedFiniteProfiles,mul_comm]
  ext j
  rw [mixedSeriesStripExpressions,terminalLinearCombination_eval,hp]
  change (C.layout.symm ((mixedEquiv _ _ _) ((mixedEquiv _ _ _).symm _))) j = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

def mixedSeriesFirstValueExpression {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (ι : Fin a ↪ Fin D) (A : ℝ) (L : BoundedAnalyticOperation a) : TerminalExpression P :=
  .analytic a L (mixedSeriesStripExpressions C N P ι A true
    (liftCallFreeTerminal P ι (mixedInputExpression C)))

theorem mixedSeriesFirstValueExpression_eval {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (ι : Fin a ↪ Fin D) (A : ℝ) (L : BoundedAnalyticOperation a) (x : Space D)
    (hL : (C.layout (fun j => x (ι j))).1 ≠ 0) :
    (mixedSeriesFirstValueExpression C N P ι A L).eval x =
      L.value (mixedIntegerSeriesLeft C N A (fun j => x (ι j))) := by
  change L.value _ = _
  rw [mixedSeriesStripExpressions_eval C N P ι A true _ x hL,
    liftCallFreeTerminal_eval,mixedInputExpression_eval]
  rfl

theorem mixedSeriesFirstValueExpression_regular {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (ι : Fin a ↪ Fin D) (A : ℝ) (L : BoundedAnalyticOperation a) (x : Space D)
    (hL : (C.layout (fun j => x (ι j))).1 ≠ 0)
    (hq : N.clock (C.layout (fun j => x (ι j))).1 ≠ 0)
    (hsmall : |(A/N.clock (C.layout (fun j => x (ι j))).1)*(C.layout (fun j => x (ι j))).2.1| < 1)
    (hb : mixedIntegerSeriesLeft C N A (fun j => x (ι j)) ∈ ball L.center L.radius) :
    (mixedSeriesFirstValueExpression C N P ι A L).RegularAt x := by
  refine ⟨mixedSeriesStripExpressions_regular C N P ι A true _ x hq hsmall
    ((liftCallFreeTerminal_regular _ _ _ _).mpr (terminalLinearExpression_regular _ _)),?_⟩
  rw [mixedSeriesStripExpressions_eval C N P ι A true _ x hL,
    liftCallFreeTerminal_eval,mixedInputExpression_eval]
  exact hb

end Hilbert16.RawPackets
