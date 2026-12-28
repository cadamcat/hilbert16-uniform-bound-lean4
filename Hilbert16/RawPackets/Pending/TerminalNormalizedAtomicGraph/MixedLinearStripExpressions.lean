import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LinearArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LinearCallFreePullback
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearPullbackCompatibility
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedOppositeProfileExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesStripExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSmallExponential
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSourceLinearPullbackCompatibility
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Independent strip expressions after a linear change of old coordinates -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

def liftLinearTerminal {a b D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (ι : Fin b ↪ Fin D) (L : Space b →L[ℝ] Space a)
    (e : CallFreeTerminalExpression a) (h : linearPullbackCompatible e) : TerminalExpression P :=
  liftCallFreeTerminal P ι (linearPullbackTerminal L e h)

theorem liftLinearTerminal_eval {a b D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (ι : Fin b ↪ Fin D) (L : Space b →L[ℝ] Space a)
    (e : CallFreeTerminalExpression a) (h : linearPullbackCompatible e) (x : Space D) :
    (liftLinearTerminal P ι L e h).eval x = e.eval (L (fun j => x (ι j))) := by
  rw [liftLinearTerminal,liftCallFreeTerminal_eval,linearPullbackTerminal_eval]

theorem liftLinearTerminal_regular {a b D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (ι : Fin b ↪ Fin D) (L : Space b →L[ℝ] Space a)
    (e : CallFreeTerminalExpression a) (h : linearPullbackCompatible e) (x : Space D) :
    (liftLinearTerminal P ι L e h).RegularAt x ↔ e.RegularAt (L (fun j => x (ι j))) := by
  rw [liftLinearTerminal,liftCallFreeTerminal_regular,linearPullbackTerminal_regular]

variable {a b D calls : ℕ} {K : ScalarKernel a} {S : MixedSpec}
  (C : MixedCertificate K S) (N : MixedChargeNormalization S)
  (P : Fin calls → PrimitiveCall D) (ι : Fin b ↪ Fin D) (L : Space b →L[ℝ] Space a)

/-- Only the pure coefficient, clock and profile expressions are pulled
back; the incoming state remains an independent expression in the full
ambient call family. Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
def mixedLinearStripPack (A : ℝ) (left : Bool) (z : TerminalExpression P) :=
  mixedExpressionPack (.constant (A*(N.scale : ℝ)))
    (liftLinearTerminal P ι L (mixedCutClockProductExpression C N A)
      (mixedCutClockProductExpression_linearCompatible C N A))
    (fun j => if left then liftLinearTerminal P ι L (mixedLeftExpression C j)
        (terminalLinearExpression_linearCompatible _)
      else liftLinearTerminal P ι L (mixedLeftOppositeExpression C N A j)
        (mixedOppositeProfileExpression_linearCompatible C N A _ j _
          (terminalLinearExpression_linearCompatible _)))
    (fun j => if left then liftLinearTerminal P ι L (mixedRightOppositeExpression C N A j)
        (mixedOppositeProfileExpression_linearCompatible C N A _ j _
          (terminalLinearExpression_linearCompatible _))
      else liftLinearTerminal P ι L (mixedRightExpression C j)
        (terminalLinearExpression_linearCompatible _))
    z (fun j => liftLinearTerminal P ι L (mixedParameterExpression C j)
      (terminalLinearExpression_linearCompatible _))

theorem mixedLinearStripPack_eval (A : ℝ) (left : Bool) (z : TerminalExpression P) (x : Space D) :
    (fun j => (mixedLinearStripPack C N P ι L A left z j).eval x) =
      (fun j => (mixedStripExpressions C N Fin.elim0 (Function.Embedding.refl _) A left
        (.constant (z.eval x)) j).eval (L (fun j => x (ι j)))) := by
  unfold mixedLinearStripPack mixedStripExpressions
  rw [mixedExpressionPack_eval,mixedExpressionPack_eval]
  cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  all_goals
    apply congrArg (mixedEquiv S.left.count S.right.count S.ordinaryDimension).symm
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_))))
    · dsimp only
      erw [liftLinearTerminal_eval,liftCallFreeTerminal_eval]
      rfl
    · funext j
      dsimp only
      erw [liftLinearTerminal_eval,liftCallFreeTerminal_eval]
      rfl
    · funext j
      dsimp only
      erw [liftLinearTerminal_eval,liftCallFreeTerminal_eval]
      rfl
    · funext j
      dsimp only
      erw [liftLinearTerminal_eval,liftCallFreeTerminal_eval]
      rfl

theorem mixedLinearStripPack_regular (A : ℝ) (left : Bool) (z : TerminalExpression P) (x : Space D)
    (hq : N.clock (C.layout (L (fun j => x (ι j)))).1 ≠ 0)
    (hs : |(A/N.clock (C.layout (L (fun j => x (ι j)))).1)*
      (C.layout (L (fun j => x (ι j)))).2.1| < 1)
    (hz : z.RegularAt x) : ∀ j, (mixedLinearStripPack C N P ι L A left z j).RegularAt x := by
  apply mixedExpressionPack_regular
  · trivial
  · exact (liftLinearTerminal_regular _ _ _ _ _ _).mpr
      (mixedCutClockProductExpression_regular C N A _ hq)
  · intro j
    cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact (liftLinearTerminal_regular _ _ _ _ _ _).mpr
        (mixedOppositeProfileExpression_regular C N A _ _ _ _
          (terminalLinearExpression_regular _ _) hq hs)
    · exact (liftLinearTerminal_regular _ _ _ _ _ _).mpr (terminalLinearExpression_regular _ _)
  · intro j
    cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact (liftLinearTerminal_regular _ _ _ _ _ _).mpr (terminalLinearExpression_regular _ _)
    · exact (liftLinearTerminal_regular _ _ _ _ _ _).mpr
        (mixedOppositeProfileExpression_regular C N A _ _ _ _
          (terminalLinearExpression_regular _ _) hq hs)
  · exact hz
  · intro j
    exact (liftLinearTerminal_regular _ _ _ _ _ _).mpr (terminalLinearExpression_regular _ _)

def mixedLinearStripExpressions (A : ℝ) (left : Bool) (z : TerminalExpression P)
    (j : Fin a) : TerminalExpression P :=
  terminalLinearCombination ((ContinuousLinearMap.proj j).comp
    (C.layout.symm.toContinuousLinearMap.comp
      (mixedEquiv S.left.count S.right.count S.ordinaryDimension).toContinuousLinearMap))
    (mixedLinearStripPack C N P ι L A left z)

theorem mixedLinearStripExpressions_eval (A : ℝ) (left : Bool) (z : TerminalExpression P) (x : Space D)
    (hL : (C.layout (L (fun j => x (ι j)))).1 ≠ 0) :
    (fun j => (mixedLinearStripExpressions C N P ι L A left z j).eval x) =
      mixedEndpointArguments C (A/N.clock (C.layout (L (fun j => x (ι j)))).1) left
        (L (fun j => x (ι j))) (z.eval x) := by
  have h := mixedSeriesStripExpressions_eval C N Fin.elim0 (Function.Embedding.refl _)
    A left (.constant (z.eval x)) (L (fun j => x (ι j))) hL
  apply Eq.trans _ h
  ext j
  rw [mixedLinearStripExpressions,terminalLinearCombination_eval,mixedLinearStripPack_eval]
  rw [mixedSeriesStripExpressions,terminalLinearCombination_eval]

theorem mixedLinearStripExpressions_regular (A : ℝ) (left : Bool) (z : TerminalExpression P) (x : Space D)
    (hq : N.clock (C.layout (L (fun j => x (ι j)))).1 ≠ 0)
    (hs : |(A/N.clock (C.layout (L (fun j => x (ι j)))).1)*
      (C.layout (L (fun j => x (ι j)))).2.1| < 1)
    (hz : z.RegularAt x) : ∀ j, (mixedLinearStripExpressions C N P ι L A left z j).RegularAt x :=
  fun _ => terminalLinearCombination_regular _ _ x
    (mixedLinearStripPack_regular C N P ι L A left z x hq hs hz)

end Hilbert16.RawPackets
