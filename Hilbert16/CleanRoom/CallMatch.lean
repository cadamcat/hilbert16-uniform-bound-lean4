import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.ComparedArguments
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EstimateEquality
import Hilbert16.CleanRoom.ExposedAdmission
import Hilbert16.CleanRoom.ExposedCalls
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredHistory
/-! # The same analytic call before and after exponent collection

The old arguments can be read with or without their monomial
names. The real identity on the previous chart transports both
estimates to the original syntax. Thus the same new occurrence
matches the actual old call and also its expanded form.
Source: `05-elimination.tex:264–281,283–293,310–332,452–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy B s pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U W Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time : ℕ → ℕ} {h : I.Earlier E} {dim : I.k = E.k} {p : CommonInputs U E R.mode.fresh}
  {G : ComplexSpace s → ℂ} {O : Set (ComplexSpace s)}
  {fs : Fin s → PacketFormula (U.d + 1) U.n U.m U.k}
  {gs : Fin s → PacketFormula (E.d + 1) E.n E.m E.k}

abbrev EndpointCall (U : Endpoint source) := AnalyticCall (U.d + 1) U.n U.m U.k

def callMatch (R : LiftRequest X I L) (V : Segment X I Z) (U E : Endpoint source)
    (pw order accuracy : ℕ) (op : EndpointCall U) (new : EndpointCall E) : Prop :=
  let named := Factors.named U.m U.instructions
  ∀ old : EndpointCall U, old.expose named = op.expose named →
    Stage.wellFormed U.slots U.anchors (.analytic old.arity old.eval old.room old.args) →
    ∃ σ, R.compareArguments V R.ambientReferenceTransverse pw order accuracy
      ⟨U, old⟩ ⟨E, new⟩ σ

theorem callMatch.expose {V : Segment X I Z} (op : EndpointCall U) (new : EndpointCall E)
    (matchOld : R.callMatch V U E pw order accuracy
      (op.expose (Factors.named U.m U.instructions)) new) :
    R.callMatch V U E pw order accuracy op new := by
  intro old same adm
  exact matchOld old (same.trans (op.expose_twice (Factors.named U.m U.instructions)).symm) adm

theorem same_arguments (other : Fin s → PacketFormula (U.d + 1) U.n U.m U.k)
    (same : ∀ i, (other i).exposed U.instructions = (fs i).exposed U.instructions)
    (i : Fin s) : EqOn (U.history.value (fs i)) (U.history.value (other i)) U.field.core.realDomain := by
  intro x hx
  rw [← U.exposed_value (fs i) hx, ← U.exposed_value (other i) hx, same i]

set_option maxHeartbeats 2400000 in
theorem bothEstimates.call_match (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputs h dim p pw)
    (valid : Stage.wellFormed E.slots E.anchors (.analytic s G O gs))
    {loss : Fin s → ℕ}
    (args : ∀ j, R.bothEstimates h dim p pw B order (accuracy + 1) (loss j)
      (U.history.value (fs j)) (E.history.value (gs j)))
    (V : Segment X I Z) (hk : I.k = W.k)
    (keep : V.retention = R.retention) (init : I.Earlier W) (start : W.Earlier E) (tail : E.Earlier Z)
    (stable : W.StableThrough Z (fun j => Fin.cast hk (V.retention.free j))
      (V.hitScale R.ambientReferenceTransverse) pw) :
    R.callMatch V U E pw order accuracy ⟨s, G, O, fs⟩ ⟨s, G, O, gs⟩ := by
  intro old same adm
  obtain ⟨t, H, Q, other⟩ := old
  simp only [AnalyticCall.expose, AnalyticCall.mk.injEq] at same
  obtain ⟨rfl, fEq, oEq, argsEq⟩ := same
  obtain rfl := eq_of_heq fEq
  obtain rfl := eq_of_heq oEq
  have eq := eq_of_heq argsEq
  have agree (i) := same_arguments (U := U) (fs := fs) other (congrFun eq) i
  exact ⟨_, arguments (fs := other) calculus equation test adm valid
    (fun j => (args j).congr_old calculus equation test (agree j)) V hk keep init start tail stable⟩

#print axioms callMatch.expose
#print axioms same_arguments
#print axioms bothEstimates.call_match

end Hilbert16.CleanRoom.LiftRequest
