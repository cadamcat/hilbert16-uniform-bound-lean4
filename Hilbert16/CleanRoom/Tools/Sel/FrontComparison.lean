import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontComparison
import Hilbert16.CleanRoom.FrontGerms
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.ComparedGerm
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrialBlock
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The common ordinary coefficients on the replayed chart, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:319–332,408–418,474–493,970–978`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace LiftRequest

variable {T : Type} {m n k e r pw accuracy s : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {hk : I.k = E.k} {p : CommonInputs U E R.mode.fresh} {time : ℕ → ℕ}
  {f : U.Expression} {g : E.Expression}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem OrdinaryComparison.coefficients_sel (calculus : Packages.FormulaPacketClosure source)
    (test : R.testInputsSel fr h hk p pw) (one : 1 ≤ accuracy)
    (ok : (U.history.packet f).isSome) (pos : ((U.history.packet f).get ok).Positive)
    (ok' : (E.history.packet g).isSome) (pos' : ((E.history.packet g).get ok').Positive)
    (near : R.OrdinaryComparison p accuracy (U.history.value f) (E.history.value g)) (sign : Bool) :
    (((E.history.packet g).get ok').core.tree.array sign).coeff 0 =
      alongInputs p.ordinary p.base ((((U.history.packet f).get ok).core.tree.array sign).coeff 0) := by
  obtain ⟨old⟩ := U.history.formula_limit f ok pos
  obtain ⟨new⟩ := E.history.formula_limit g ok' pos'
  rw [old.zero_coefficient, new.zero_coefficient]
  exact alongInputs.real p.ordinary p.base old.analytic_at new.analytic_at
    (near.germ_sel calculus test one ok pos ok' old new)

theorem OrdinaryComparison.equations_front_sel (calculus : Packages.FormulaPacketClosure source)
    (test : R.testInputsSel fr h hk p pw) (one : 1 ≤ accuracy)
    (eq : R.openingEquation h time) (thick : R.mode.fresh = 1) (clock : Tendsto time atTop atTop)
    {idx : Fin s → Fin (U.d + 1)} {idx' : Fin s → Fin (E.d + 1)}
    (near : R.OrdinaryComparison p accuracy (U.equations idx rfl) (E.equations idx' rfl)) :
    GermTuple.read (E.slots ∘ idx') =
      GermTuple.front R.mode.baseValue (GermTuple.read (U.slots ∘ idx)) := by
  have size := p.count.trans (congrArg (U.n + ·) thick)
  have keep (i : Fin U.n) := (test.2.1 i).trans (congrArg (· + i.val) thick)
  refine (front_tuples R.mode.baseValue p.ordinary p.base size keep (eq.first thick clock)
    (f := fun i side => ((U.slots (idx i)).core.tree.array side).coeff 0)
    (g := fun i side => ((E.slots (idx' i)).core.tree.array side).coeff 0) ?_).1
  intro i sign
  exact OrdinaryComparison.coefficients_sel (f := .base (idx i)) (g := .base (idx' i))
    calculus test one rfl (U.history.positive _) rfl (E.history.positive _) (near.component i) sign

end LiftRequest

end Hilbert16.CleanRoom

#print axioms Hilbert16.CleanRoom.LiftRequest.OrdinaryComparison.coefficients_sel
#print axioms Hilbert16.CleanRoom.LiftRequest.OrdinaryComparison.equations_front_sel
