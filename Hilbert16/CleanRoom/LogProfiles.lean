import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.BothCoordinate
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.CallEvaluation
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
import Hilbert16.CleanRoom.LogQuotient
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
/-! # The two ordinary argument tuples at a promotion

The projected exponential retains the original arguments in their
old order. The affine remainder on the enlarged tuple, including
the operation with the opposite sign, reads the same inputs.
Both tuples are evaluated on the independent chart.
Source: `05-elimination.tex:103–115,254–269,310–317,408–423,474–493`. -/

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

theorem projected_calls (p : CommonInputs U E l) (c : ℝ) (a : Space U.n) :
    (p.projectedLog c a).calls = [projectedCall p c a] := by
  have empty : (List.ofFn fun _ : Fin (PacketFormula.logSupport a).card =>
      ([] : List (EndpointCall E))).flatten = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x h
    obtain ⟨xs, mem, seen⟩ := List.mem_flatten.mp h
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp mem
    cases seen
  simp only [CommonInputs.projectedLog, PacketFormula.calls, empty, List.nil_append]
  rfl

theorem projected_carries (calculus : Packages.FormulaPacketClosure source)
    (test : R.testInputs h dim p pw) (eq : R.openingEquation h time)
    (clock : StrictMono time) (thick : R.mode.fresh = 1)
    (c : ℝ) (v : Space U.n) (adm : Stage.wellFormed E.slots E.anchors (p.projectedLog c v)) :
    AnalyticSite.carries R.mode.baseValue U E (logCall U c v) (projectedCall p c v) := by
  have args (i : Fin U.n) : R.bothEstimates h dim p pw 0 0 (1 + 1) 0
      (U.history.value (.ordinary i)) (E.history.value (.ordinary (p.ordinary i))) :=
    bothEstimates.coordinate calculus eq test i
  exact bothEstimates.carried (fs := fun i => PacketFormula.ordinary (PacketFormula.logInputs v i))
    (gs := fun i => PacketFormula.ordinary (p.ordinary (PacketFormula.logInputs v i)))
    (G := PacketFormula.logOperation c (v ∘ PacketFormula.logInputs v)) (O := univ) (loss := fun _ => 0)
    calculus eq test le_rfl adm (fun i => args _) thick eq clock

/-- The limiting arguments of an affine remainder. -/
def promotionProfiles (E : Endpoint source) (v : Space E.n) : List AnalyticProfile :=
  [AnalyticProfile.coordinates E.b (PacketFormula.logSupport v)]

theorem padded_profile (calculus : Packages.FormulaPacketClosure source)
    (U E : Endpoint source) (x c : ℝ) (v : Space E.n) :
    AnalyticSite.covers x U E (promotionProfiles E v) [] [logCall E c v] := by
  refine ⟨fun _ h => (by cases h), fun t mem => ?_⟩
  obtain rfl := List.mem_singleton.mp mem
  exact .inr ⟨_, List.mem_cons_self,
    E.coordinate_profile calculus (PacketFormula.logSupport v)
      (PacketFormula.logOperation c (v ∘ PacketFormula.logInputs v)) univ⟩

theorem quotient_calls (calculus : Packages.FormulaPacketClosure source)
    (test : R.testInputs h dim p pw) (eq : R.openingEquation h time)
    (clock : StrictMono time) (thick : R.mode.fresh = 1)
    (c : ℝ) (v : Space U.n) (adm : Stage.wellFormed E.slots E.anchors (p.projectedLog c v)) :
    AnalyticSite.covers R.mode.baseValue U E (promotionProfiles E (PacketFormula.pad p.ordinary v))
      (PacketFormula.logUnit c v).calls (p.logQuotient c v).calls := by
  have first := AnalyticSite.covers.singleton (extra := promotionProfiles E (PacketFormula.pad p.ordinary v))
    (projected_carries calculus test eq clock thick c v adm)
  have last := padded_profile calculus U E R.mode.baseValue (-c) (-PacketFormula.pad p.ordinary v)
  rw [promotionProfiles, PacketFormula.logSupport_neg, ← promotionProfiles] at last
  rw [CommonInputs.logQuotient, PacketFormula.calls, projected_calls,
    PacketFormula.log_calls, PacketFormula.log_calls]
  exact first.append last

#print axioms projected_carries
#print axioms quotient_calls

end Hilbert16.CleanRoom.LiftRequest
