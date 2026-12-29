import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.CleanRoom.Calculus.OperandRulePrecision
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRule
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.Calculus.AngularPolynomialMemberRates
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
/-! # The polynomial rule at fixed operand rates

The same appended member and cuts are used as in the polynomial rule.
The rate of the new source is fixed by the finite list of operand rates.
Source: 03-separation.tex:91–112,174–205;
04-calculus.tex:223–241,245–313,407–429.
-/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus

variable {Tag : Type} {m n k s v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

private def polynomialOperandRate (source : Option (Fin s) → ℝ) : ℝ :=
  Finset.univ.inf' ⟨none, Finset.mem_univ _⟩ source

/-- The selected polynomial keeps half the minimum of the operand rates
and the context's join precision. -/
theorem polynomialRule_replyWithPrecision (X : PacketTuple C s) (p : PacketPolynomial s) (c₀ : Fin v)
    (isContext : (Y c₀).core = C) (input : Fin s → Fin v) (isInput : ∀ i, (Y (input i)).core = X.core i) :
    (polynomialRule (V := V) X p c₀ isContext input isInput G).ReplyWithPrecision
      (fun _ _ source join => (polynomialOperandRate source / 2, join none)) := by
  intro u W ι A _ _ S _ _ E
  choose src lifts reads using fun i => blockSeed_exists (R := S) (W := W.controls.withItems S) (p := p)
    (context := c₀) (input := input) isContext isInput none (E i)
  refine ⟨fun o i => match o with
    | none => src i none
    | some j => src i (some j), fun o i => ?_, ?_⟩
  · rcases o with _ | j
    · exact lifts i none
    · exact lifts i (some j)
  intro L B place same rates sameLift liftE G' growth growths paid agree _ _ source join lower
  have isC : (L (place none)).core = C := (congrArg FrameAtom.core (same none)).trans isContext
  have isI (i) : (L (place (some i))).core = X.core i := (congrArg FrameAtom.core (same (some i))).trans (isInput i)
  have contextPaid : (frameJointRequest X p (G ∘ input) (G c₀) S).Refines (W.member (place none)) := by
    have h := paid none
    change (polynomialNeed X p G c₀ input c₀ S).Refines (W.member (place none)) at h
    rwa [polynomialNeed_context] at h
  let r := polynomialOperandRate source
  have low (o : Option (Fin s)) : r ≤ (B.bounds (place o)).sourcePrecision :=
    (Finset.inf'_le _ (Finset.mem_univ o)).trans (lower o).1
  obtain ⟨cut, M, cutRates, names, _, operands, canonical, sourcePaid, joinKept⟩ :=
    polynomialMember_exists_withRates X p B G' growth rates sameLift place isC isI
      (G' := G ∘ input) (G₀ := G c₀) (fun i => growths (some i)) (growths none) S contextPaid
      (fun i => (inputSource_refines_need _ S).trans (paid (some i))) r low
  refine ⟨cut, M, cutRates, ⟨sourcePaid, (lower none).2.trans_eq joinKept.symm⟩, names, fun i => ?_, fun i => ?_, canonical.1, canonical.2⟩
  · rw [(operands i).1, evaluationCastCore_lift]
    exact liftE i
  · obtain ⟨contextReads, inputReads⟩ := reads i
    obtain ⟨_, contextCutoffs, inputCutoffs⟩ := operands i
    intro d word z here there
    change C.Cutoff ⊕ (Σ e : Fin s, (X.core e).Cutoff) at d
    rcases d with d | ⟨j, d⟩
    · have read := agreement_cast (congrArg FrameAtom.core (same none)) isContext _ _ (agree none i)
      exact ((contextCutoffs d).2 word z).trans
        ((read d word z ((contextCutoffs d).1 ▸ here) ((contextReads d).1 ▸ there)).trans ((contextReads d).2 word z))
    · have read := agreement_cast (congrArg FrameAtom.core (same (some j))) (isInput j) _ _ (agree (some j) i)
      exact ((inputCutoffs j d).2 word z).trans
        ((read d word z ((inputCutoffs j d).1 ▸ here) ((inputReads j d).1 ▸ there)).trans ((inputReads j d).2 word z))

end Hilbert16.CleanRoom.JointGrowth
