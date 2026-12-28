import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LinearCallFreePullback
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedOppositeProfileExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSmallExponential
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripExpressions
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # The independent mixed endpoint formulas support linear substitution -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

theorem liftCallFreeTerminal_linearCompatible {a b : ℕ} (ι : Fin a ↪ Fin b)
    (e : CallFreeTerminalExpression a) (h : linearPullbackCompatible e) :
    linearPullbackCompatible (liftCallFreeTerminal Fin.elim0 ι e) := by
  induction e with
  | constant c => trivial
  | coordinate j => trivial
  | primitive j word => exact Fin.elim0 j
  | affineExponential c coeff => trivial
  | rationalPower j q => exact False.elim h
  | add f g hf hg => exact ⟨hf h.1,hg h.2⟩
  | mul f g hf hg => exact ⟨hf h.1,hg h.2⟩
  | inv f hf => exact hf h
  | analytic n op args ih => exact fun j => ih j (h j)

theorem layerExpressionPack_linearCompatible {a e h p : ℕ}
    (q : CallFreeTerminalExpression a) (E : Fin e → CallFreeTerminalExpression a)
    (H : Fin h → CallFreeTerminalExpression a) (z : CallFreeTerminalExpression a)
    (η : Fin p → CallFreeTerminalExpression a)
    (hq : linearPullbackCompatible q) (hE : ∀ j, linearPullbackCompatible (E j))
    (hH : ∀ j, linearPullbackCompatible (H j)) (hz : linearPullbackCompatible z)
    (hη : ∀ j, linearPullbackCompatible (η j)) :
    ∀ j, linearPullbackCompatible (layerExpressionPack q E H z η j) := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa only [layerExpressionPack,Fin.append_left] using hq
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa only [layerExpressionPack,Fin.append_left,Fin.append_right] using hE j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa only [layerExpressionPack,Fin.append_left,Fin.append_right] using hH j
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simpa only [layerExpressionPack,Fin.append_left,Fin.append_right] using hz
        · simpa only [layerExpressionPack,Fin.append_right] using hη j

theorem mixedExpressionPack_linearCompatible {a e h p : ℕ}
    (L W : CallFreeTerminalExpression a) (E : Fin e → CallFreeTerminalExpression a)
    (H : Fin h → CallFreeTerminalExpression a) (z : CallFreeTerminalExpression a)
    (η : Fin p → CallFreeTerminalExpression a)
    (hL : linearPullbackCompatible L) (hW : linearPullbackCompatible W)
    (hE : ∀ j, linearPullbackCompatible (E j)) (hH : ∀ j, linearPullbackCompatible (H j))
    (hz : linearPullbackCompatible z) (hη : ∀ j, linearPullbackCompatible (η j)) :
    ∀ j, linearPullbackCompatible (mixedExpressionPack L W E H z η j) := by
  intro j
  refine Fin.addCases (fun _ => ?_) (fun j => ?_) j
  · simpa only [mixedExpressionPack,Fin.append_left] using hL
  · simpa only [mixedExpressionPack,Fin.append_right] using
      layerExpressionPack_linearCompatible W E H z η hW hE hH hz hη j

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  (N : MixedChargeNormalization S)

theorem mixedCutClockProductExpression_linearCompatible (A : ℝ) :
    linearPullbackCompatible (mixedCutClockProductExpression C N A) :=
  ⟨⟨trivial,⟨trivial,terminalLinearExpression_linearCompatible _⟩⟩,
    terminalLinearExpression_linearCompatible _⟩

theorem mixedOppositeProfileExpression_linearCompatible (A : ℝ) (R : MixedRateList)
    (j : Fin R.count) (e : CallFreeTerminalExpression a) (he : linearPullbackCompatible e) :
    linearPullbackCompatible (mixedOppositeProfileExpression C N A R j e) :=
  ⟨he,trivial,fun _ => mixedCutClockProductExpression_linearCompatible C N A⟩

theorem mixedStripExpressions_linearCompatible {b : ℕ} (ι : Fin a ↪ Fin b)
    (A : ℝ) (left : Bool) (z : CallFreeTerminalExpression b) (hz : linearPullbackCompatible z) :
    ∀ j, linearPullbackCompatible (mixedStripExpressions C N Fin.elim0 ι A left z j) := by
  apply mixedExpressionPack_linearCompatible
  · trivial
  · exact liftCallFreeTerminal_linearCompatible ι _ (mixedCutClockProductExpression_linearCompatible C N A)
  · intro j
    apply liftCallFreeTerminal_linearCompatible
    cases left
    · exact mixedOppositeProfileExpression_linearCompatible C N A _ j _
        (terminalLinearExpression_linearCompatible _)
    · exact terminalLinearExpression_linearCompatible _
  · intro j
    apply liftCallFreeTerminal_linearCompatible
    cases left
    · exact terminalLinearExpression_linearCompatible _
    · exact mixedOppositeProfileExpression_linearCompatible C N A _ j _
        (terminalLinearExpression_linearCompatible _)
  · exact hz
  · exact fun _ => liftCallFreeTerminal_linearCompatible ι _ (terminalLinearExpression_linearCompatible _)

theorem mixedLeftStripExpressions_linearCompatible (A : ℝ) :
    ∀ j, linearPullbackCompatible (mixedLeftStripExpressions C N A j) :=
  mixedStripExpressions_linearCompatible C N (Function.Embedding.refl _) A true _
    (terminalLinearExpression_linearCompatible _)

end Hilbert16.RawPackets
