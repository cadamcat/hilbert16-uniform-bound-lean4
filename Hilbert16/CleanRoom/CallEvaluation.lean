import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.CallMatch
import Hilbert16.CleanRoom.CarriedCalls
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EstimateEquality
import Hilbert16.CleanRoom.ExposedCalls
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontArguments
import Hilbert16.CleanRoom.FrontGerms
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.FrontSignatures
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
/-! # The common germs at an analytic node

The arguments have already been compared before the analytic
evaluation takes place. Transfer the ordinary comparison to
each occurrence with the same exposed operands. The analytic
operation itself, and hence any identity operation, is unchanged.
Source: `05-elimination.tex:264–281,310–317,408–423,474–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy B s pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time : ℕ → ℕ} {h : I.Earlier E} {dim : I.k = E.k} {p : CommonInputs U E R.mode.fresh}
  {G : ComplexSpace s → ℂ} {O : Set (ComplexSpace s)}
  {fs : Fin s → U.Expression} {gs : Fin s → E.Expression}

/-- The clock here is the clock of the actual formula store.
The comparison of the formula can be made before that clock
is selected. -/
def carriesCalls (R : LiftRequest X I L) (h : I.Earlier E)
    (f : U.Expression) (g : E.Expression) : Prop :=
  R.mode.fresh = 1 → ∀ t : ℕ → ℕ, R.openingEquation h t → StrictMono t →
    AnalyticSite.covers R.mode.baseValue U E [] f.calls g.calls

theorem bothEstimates.carried (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputs h dim p pw)
    (one : 1 ≤ accuracy) (valid : Stage.wellFormed E.slots E.anchors (.analytic s G O gs))
    {loss : Fin s → ℕ}
    (args : ∀ j, R.bothEstimates h dim p pw B order (accuracy + 1) (loss j)
      (U.history.value (fs j)) (E.history.value (gs j)))
    (thick : R.mode.fresh = 1) {t : ℕ → ℕ} (actual : R.openingEquation h t) (clock : StrictMono t) :
    AnalyticSite.carries R.mode.baseValue U E ⟨s, G, O, fs⟩ ⟨s, G, O, gs⟩ := by
  intro old same adm
  obtain ⟨a, H, Q, other⟩ := old
  simp only [AnalyticCall.expose, AnalyticCall.mk.injEq] at same
  obtain ⟨rfl, fEq, oEq, argsEq⟩ := same
  obtain rfl := eq_of_heq fEq
  obtain rfl := eq_of_heq oEq
  have eq := eq_of_heq argsEq
  have agree (i) := same_arguments (U := U) (fs := fs) other (congrFun eq) i
  exact ⟨OrdinaryComparison.arguments_front (fs := other) calculus test one actual thick
    clock.tendsto_atTop adm valid
    (fun j => ((args j).congr_old calculus equation test (agree j)).values calculus equation test),
    fun id => id⟩

theorem carriesCalls.analytic (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputs h dim p pw)
    (one : 1 ≤ accuracy) (valid : Stage.wellFormed E.slots E.anchors (.analytic s G O gs))
    {loss : Fin s → ℕ}
    (args : ∀ j, R.bothEstimates h dim p pw B order (accuracy + 1) (loss j)
      (U.history.value (fs j)) (E.history.value (gs j)))
    (calls : ∀ i, R.carriesCalls h (fs i) (gs i)) :
    R.carriesCalls h (.analytic s G O fs) (.analytic s G O gs) := by
  intro thick t actual clock
  rw [PacketFormula.calls, PacketFormula.calls]
  exact (AnalyticSite.covers.family (as := fun i => (fs i).calls) (bs := fun i => (gs i).calls)
    (fun i => calls i thick t actual clock)).append
    (.singleton (bothEstimates.carried calculus equation test one valid args thick actual clock))

variable {f g : U.Expression} {v z : E.Expression}

theorem carriesCalls.empty (old : f.calls = []) (new : v.calls = []) : R.carriesCalls h f v := by
  intro _ _ _ _
  rw [old, new]
  exact .nil

theorem carriesCalls.add (one : R.carriesCalls h f v) (two : R.carriesCalls h g z) :
    R.carriesCalls h (f.add g) (v.add z) :=
  fun thick t actual clock => (one thick t actual clock).append (two thick t actual clock)

theorem carriesCalls.mul (one : R.carriesCalls h f v) (two : R.carriesCalls h g z) :
    R.carriesCalls h (f.mul g) (v.mul z) :=
  fun thick t actual clock => (one thick t actual clock).append (two thick t actual clock)

theorem carriesCalls.distribute (one : R.carriesCalls h (f.exposed U.instructions).collected v) :
    R.carriesCalls h f v :=
  fun thick t actual clock => (one thick t actual clock).distribute f

#print axioms bothEstimates.carried
#print axioms carriesCalls.analytic
#print axioms carriesCalls.distribute

end Hilbert16.CleanRoom.LiftRequest
