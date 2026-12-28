import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.CallMatch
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
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothCoordinate
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.CallEvaluation
import Hilbert16.CleanRoom.Tools.Sel.GeneratorRoom
import Hilbert16.CleanRoom.Tools.Sel.LogArguments
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The two ordinary argument tuples at a promotion, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:103–115,254–269,310–317,408–423,474–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time : ℕ → ℕ} {h : I.Earlier E} {dim : I.k = E.k} {p : CommonInputs U E R.mode.fresh}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem projected_carries_sel (calculus : Packages.FormulaPacketClosure source)
    (test : R.testInputsSel fr h dim p pw) (eq : R.openingEquation h time)
    (clock : StrictMono time) (thick : R.mode.fresh = 1)
    (c : ℝ) (v : Space U.n) (adm : Stage.wellFormed E.slots E.anchors (p.projectedLog c v)) :
    AnalyticSite.carries R.mode.baseValue U E (logCall U c v) (projectedCall p c v) := by
  have args (i : Fin U.n) : R.bothEstimatesSel fr h dim p pw 0 0 (1 + 1) 0
      (U.history.value (.ordinary i)) (E.history.value (.ordinary (p.ordinary i))) :=
    bothEstimatesSel.coordinate calculus eq test i
  exact bothEstimatesSel.carried (fs := fun i => PacketFormula.ordinary (PacketFormula.logInputs v i))
    (gs := fun i => PacketFormula.ordinary (p.ordinary (PacketFormula.logInputs v i)))
    (G := PacketFormula.logOperation c (v ∘ PacketFormula.logInputs v)) (O := univ) (loss := fun _ => 0)
    calculus eq test le_rfl adm (fun i => args _) thick eq clock

theorem quotient_calls_sel (calculus : Packages.FormulaPacketClosure source)
    (test : R.testInputsSel fr h dim p pw) (eq : R.openingEquation h time)
    (clock : StrictMono time) (thick : R.mode.fresh = 1)
    (c : ℝ) (v : Space U.n) (adm : Stage.wellFormed E.slots E.anchors (p.projectedLog c v)) :
    AnalyticSite.covers R.mode.baseValue U E (promotionProfiles E (PacketFormula.pad p.ordinary v))
      (PacketFormula.logUnit c v).calls (p.logQuotient c v).calls := by
  have first := AnalyticSite.covers.singleton (extra := promotionProfiles E (PacketFormula.pad p.ordinary v))
    (projected_carries_sel calculus test eq clock thick c v adm)
  have last := padded_profile calculus U E R.mode.baseValue (-c) (-PacketFormula.pad p.ordinary v)
  rw [promotionProfiles, PacketFormula.logSupport_neg, ← promotionProfiles] at last
  rw [CommonInputs.logQuotient, PacketFormula.calls, projected_calls,
    PacketFormula.log_calls, PacketFormula.log_calls]
  exact first.append last

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.projected_carries_sel
#print axioms Hilbert16.CleanRoom.LiftRequest.quotient_calls_sel
