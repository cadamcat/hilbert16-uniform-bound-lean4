import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.BothArithmetic
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.CallMatch
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.LogTerms
import Hilbert16.CleanRoom.MatchSyntax
import Hilbert16.CleanRoom.MatchedSublist
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.WidthReassemble
import Hilbert16.Retest.PrefixSupport
/-! # The correction of a width corrected once before

A log remainder and an earlier correction contribute
separate operands. Keep the log remainder outside the
product of the old and new corrections. Each retained
negative factor remains a subexpression of that product.
Source: `05-elimination.tex:103–115,283–317,451–462`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw B a o : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {hk : I.k = E.k} {time slot : ℕ → ℕ}
  {p : CommonInputs U E R.mode.fresh} {V : Segment X I Z} {γ : Space U.m} {ν : Space E.m}
  {S : Set (Space U.m)} {f u : U.Expression} {g v G : E.Expression}

theorem matchedFormula.repeated_width (log : R.matchedFormula V slot pw order accuracy p f g ∅)
    (previous : R.matchedFormula V slot pw order accuracy p u v S)
    (sep : separated f u) (strict : 0 < exponentOfCoordinates U.m γ)
    (correct : R.corrects V R.ambientReferenceTransverse pw order accuracy p γ ν G) :
    R.matchedFormula V slot pw order accuracy p (.mul (.mul f u) (.monomial γ))
      (.mul (.mul g (.mul v G)) (.monomial ν)) S := by
  refine ⟨⟨.correctedAgain (.inr strict) sep correct log.1.some previous.1.some⟩,
    ?_, ?_, ?_⟩
  · simpa only [PacketFormula.calls, List.append_nil] using
      log.2.1.append (previous.2.1.append (matchedSublist.nil _ G.calls))
  · intro j read unnamed
    rcases read with (left | right) | bad
    · exact .inl (.inl (log.2.2.1 j left unnamed))
    · exact .inl (.inr (.inl (previous.2.2.1 j right unnamed)))
    · exact False.elim bad
  · exact previous.factor (fun _ hx => List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_left _ hx))))))

theorem bothEstimates.repeated_width (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputs h hk p pw)
    (log : R.bothEstimates h hk p pw B o a 0 (U.history.value f) (E.history.value g))
    (previous : R.bothEstimates h hk p pw B o a 0 (U.history.value u) (E.history.value v))
    (factor : R.bothEstimates h hk p pw B o a 0 (U.history.value (.monomial γ))
      (E.history.value (G.mul (.monomial ν)))) :
    R.bothEstimates h hk p pw B o a 0 (U.history.value ((f.mul u).mul (.monomial γ)))
      (E.history.value ((g.mul (v.mul G)).mul (.monomial ν))) := by
  have product : R.bothEstimates h hk p pw B o a 0
      (U.history.value (f.mul u)) (E.history.value (g.mul v)) :=
    bothEstimates.mul (accuracy := a) (b₁ := 0) (b₂ := 0) calculus equation test log previous
  have eq : E.history.value ((g.mul (v.mul G)).mul (.monomial ν)) =
      E.history.value (((g.mul v).mul G).mul (.monomial ν)) := by
    funext x
    exact congrArg (· * monomialValue E.field ν x)
      (mul_assoc (E.history.value g x) (E.history.value v x) (E.history.value G x)).symm
  rw [eq]
  exact product.width_product calculus equation test factor

#print axioms matchedFormula.repeated_width
#print axioms bothEstimates.repeated_width

end Hilbert16.CleanRoom.LiftRequest
