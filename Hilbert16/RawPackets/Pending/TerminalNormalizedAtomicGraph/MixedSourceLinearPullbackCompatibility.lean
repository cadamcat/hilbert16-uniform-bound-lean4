import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LinearArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LinearCallFreePullback
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearPullbackCompatibility
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesStripExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSmallExponential
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripExpressions
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Every actual mixed source argument is preserved by the linear coordinate substitution -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.MatchingSystems

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  (N : MixedChargeNormalization S)

theorem mixedIntegerParameterExpressions_linearCompatible (A : ℝ) :
    ∀ j, linearPullbackCompatible (mixedIntegerParameterExpressions C N A j) := by
  intro j
  simp only [mixedIntegerParameterExpressions]
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa only [Fin.cons_zero] using (mixedCutClockProductExpression_linearCompatible C N A).1
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.cons_succ,Fin.append_left]
      exact terminalLinearExpression_linearCompatible _
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
          simp only [Fin.cons_succ,Fin.append_left,Fin.append_right] <;>
            exact terminalLinearExpression_linearCompatible _
      · simp only [Fin.cons_succ,Fin.append_right]
        exact terminalLinearExpression_linearCompatible _

theorem terminalLinearCombination_linearCompatible {b d : ℕ} (L : Space b →L[ℝ] ℝ)
    (f : Fin b → CallFreeTerminalExpression d) (hf : ∀ j, linearPullbackCompatible (f j)) :
    linearPullbackCompatible (terminalLinearCombination L f) := by
  apply terminalSum_linearCompatible
  intro e he
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
  exact ⟨trivial,hf j⟩

theorem mixedSeriesStripExpressions_linearCompatible {b : ℕ} (ι : Fin a ↪ Fin b)
    (A : ℝ) (left : Bool) (z : CallFreeTerminalExpression b) (hz : linearPullbackCompatible z) :
    ∀ j, linearPullbackCompatible (mixedSeriesStripExpressions C N Fin.elim0 ι A left z j) :=
  fun _ => terminalLinearCombination_linearCompatible _ _
    (mixedStripExpressions_linearCompatible C N ι A left z hz)

theorem mixedSeriesFirstValueExpression_linearCompatible {b : ℕ} (ι : Fin a ↪ Fin b)
    (A : ℝ) (L : BoundedAnalyticOperation a) :
    linearPullbackCompatible (mixedSeriesFirstValueExpression C N Fin.elim0 ι A L) :=
  mixedSeriesStripExpressions_linearCompatible C N ι A true _
    (liftCallFreeTerminal_linearCompatible ι _ (terminalLinearExpression_linearCompatible _))

theorem mixedSeriesStateExpressions_linearCompatible {b : ℕ} (ι : Fin a ↪ Fin b)
    (v A : ℝ) (z : CallFreeTerminalExpression b) (hz : linearPullbackCompatible z) :
    ∀ j, linearPullbackCompatible (mixedSeriesStateExpressions C N Fin.elim0 ι v A z j) := by
  apply layerExpressionPack_linearCompatible
  · exact ⟨liftCallFreeTerminal_linearCompatible ι _
      ⟨trivial,terminalLinearExpression_linearCompatible _⟩,trivial⟩
  · intro j
    apply liftCallFreeTerminal_linearCompatible
    split_ifs <;> first | exact ⟨terminalLinearExpression_linearCompatible _,trivial⟩ | trivial
  · intro j
    apply liftCallFreeTerminal_linearCompatible
    split_ifs <;> first | exact ⟨terminalLinearExpression_linearCompatible _,trivial⟩ | trivial
  · exact ⟨hz,trivial⟩
  · exact fun j => liftCallFreeTerminal_linearCompatible ι _
      (mixedIntegerParameterExpressions_linearCompatible C N A j)

/-- Every independent actual source slot admits the normalized linear
substitution, including its ordinary incoming-state operation.
Source: 10-terminal.tex:846–945; 11-counting.tex:742–778. -/
theorem mixedSeriesSourceExpressions_linearCompatible {b : ℕ} (ι : Fin a ↪ Fin b)
    (v A : ℝ) (L : BoundedAnalyticOperation a) :
    ∀ j, linearPullbackCompatible (mixedSeriesSourceExpressions C N Fin.elim0 ι v A L j) :=
  mixedSeriesStateExpressions_linearCompatible C N ι v A _
    (mixedSeriesFirstValueExpression_linearCompatible C N ι A L)

end Hilbert16.RawPackets
