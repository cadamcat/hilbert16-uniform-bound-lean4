import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.CarriedCalls
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.FrontSpecial
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.LogArguments
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.CleanRoom.LogProfiles
import Hilbert16.CleanRoom.LogQuotient
import Hilbert16.CleanRoom.LogTransport
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.LogProfiles
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.Relative
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Tools.TaylorSliceSel
/-! # The argument tuples of the corrected promotion, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:103–115,264–281,295–317,408–423,474–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw B o a order accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time : ℕ → ℕ} {h : I.Earlier E} {dim : I.k = E.k} {p : CommonInputs U E R.mode.fresh}
  {γ : Space U.m} {ν : Space E.m} {G g : E.Expression} {f : U.Expression}
  {c : ℝ} {v : Space U.n}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

namespace LiftRequest

theorem log_tuple_sel (calculus : Packages.FormulaPacketClosure source)
    (test : R.testInputsSel fr h dim p pw)
    (valid : Stage.wellFormed E.slots E.anchors (p.projectedLog c v))
    (none : G.calls = []) :
    R.carriesPromotion h ((PacketFormula.logUnit c v).mul (.monomial γ))
      (((PacketFormula.logUnit c (PacketFormula.pad p.ordinary v)).mul
        ((p.logQuotient c v).mul G)).mul (.monomial ν)) (PacketFormula.pad p.ordinary v) := by
  intro thick t eq clock
  have cmp := quotient_calls_sel calculus test eq clock thick c v valid
  have head := padded_profile calculus U E R.mode.baseValue c (PacketFormula.pad p.ordinary v)
  simp only [PacketFormula.calls, none, List.append_nil, PacketFormula.log_calls] at cmp ⊢
  exact ⟨head.append cmp, logCall E c (PacketFormula.pad p.ordinary v),
    List.mem_cons_self, E.coordinate_profile calculus _ _ univ⟩

theorem repeated_tuple_sel (calculus : Packages.FormulaPacketClosure source)
    (test : R.testInputsSel fr h dim p pw)
    (valid : Stage.wellFormed E.slots E.anchors (p.projectedLog c v))
    (none : G.calls = []) (prior : R.carriesCalls h f g) :
    R.carriesPromotion h (((PacketFormula.logUnit c v).mul f).mul (.monomial γ))
      (((PacketFormula.logUnit c (PacketFormula.pad p.ordinary v)).mul
        (g.mul ((p.logQuotient c v).mul G))).mul (.monomial ν)) (PacketFormula.pad p.ordinary v) := by
  intro thick t eq clock
  have cmp := quotient_calls_sel calculus test eq clock thick c v valid
  have head := padded_profile calculus U E R.mode.baseValue c (PacketFormula.pad p.ordinary v)
  have old := (prior thick t eq clock).enlarge
    (more := promotionProfiles E (PacketFormula.pad p.ordinary v))
    (by simp [promotionProfiles, List.subset_def])
  simp only [PacketFormula.calls, none, List.append_nil, PacketFormula.log_calls] at cmp ⊢
  exact ⟨head.append (cmp.append old).swap, logCall E c (PacketFormula.pad p.ordinary v),
    List.mem_cons_self, E.coordinate_profile calculus _ _ univ⟩

theorem bothEstimatesSel.with_quotient (c : ℝ) (v : Space U.n)
    (factor : R.bothEstimatesSel fr h dim p pw B o a 0 (U.history.value (.monomial γ))
      (E.history.value (G.mul (.monomial ν)))) :
    R.bothEstimatesSel fr h dim p pw B o a 0 (U.history.value (.monomial γ))
      (E.history.value (((p.logQuotient c v).mul G).mul (.monomial ν))) := by
  have same : E.history.value (((p.logQuotient c v).mul G).mul (.monomial ν)) =
      E.history.value (G.mul (.monomial ν)) := by
    funext x
    exact congrArg (· * monomialValue E.field ν x) (congrFun (p.log_product_value c v G) x)
  rw [same]
  exact factor

theorem correctsSel.with_quotient {Z : Endpoint source} {V : Segment X I Z}
    (good : Correction E (some ((p.logQuotient c v).mul G)))
    (correct : R.correctsSel fr V R.ambientReferenceTransverse pw order accuracy p γ ν G) :
    R.correctsSel fr V R.ambientReferenceTransverse pw order accuracy p γ ν
      ((p.logQuotient c v).mul G) := by
  refine ⟨correct.1, good, ?_⟩
  unfold relativeSel
  rw [p.log_product_value]
  exact correct.2.2

end LiftRequest

end Hilbert16.CleanRoom

#print axioms Hilbert16.CleanRoom.LiftRequest.log_tuple_sel
#print axioms Hilbert16.CleanRoom.LiftRequest.repeated_tuple_sel
#print axioms Hilbert16.CleanRoom.LiftRequest.bothEstimatesSel.with_quotient
#print axioms Hilbert16.CleanRoom.LiftRequest.correctsSel.with_quotient
