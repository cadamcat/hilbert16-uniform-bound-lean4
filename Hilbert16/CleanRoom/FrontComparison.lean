import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.ComparedGerm
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontGerms
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PromotionResponse
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessEquation
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrialBlock
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The common ordinary coefficients on the replayed chart

The thickness equation gives the first base coordinate on every
selected prefix. The remaining coordinates are the center inputs.
An ordinary comparison of positive accuracy identifies the pullback
of each limiting coefficient, including each row of a regular system.
Source: `05-elimination.tex:319–332,408–418,474–493,970–978`. -/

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

theorem openingEquation.first (eq : R.openingEquation h time)
    (thick : R.mode.fresh = 1) (clock : Tendsto time atTop atTop) :
    ∃ j : Fin E.n, j.val = 0 ∧ E.b j = R.mode.baseValue := by
  unfold openingEquation at eq
  cases mode : R.mode with
  | promotion =>
    rw [mode] at thick
    cases thick
  | thickness b u floor =>
    rw [mode] at eq
    obtain ⟨j, zero, along, _⟩ := eq
    refine ⟨j, zero, ?_⟩
    have read := tendsto_pi_nhds.mp E.anchors.ordinary_converges j
    have lim := (R.openingParameter_limit mode).comp clock
    exact tendsto_nhds_unique (read.congr' along) lim

theorem OrdinaryComparison.coefficients (calculus : Packages.FormulaPacketClosure source)
    (test : R.testInputs h hk p pw) (one : 1 ≤ accuracy)
    (ok : (U.history.packet f).isSome) (pos : ((U.history.packet f).get ok).Positive)
    (ok' : (E.history.packet g).isSome) (pos' : ((E.history.packet g).get ok').Positive)
    (near : R.OrdinaryComparison p accuracy (U.history.value f) (E.history.value g)) (sign : Bool) :
    (((E.history.packet g).get ok').core.tree.array sign).coeff 0 =
      alongInputs p.ordinary p.base ((((U.history.packet f).get ok).core.tree.array sign).coeff 0) := by
  obtain ⟨old⟩ := U.history.formula_limit f ok pos
  obtain ⟨new⟩ := E.history.formula_limit g ok' pos'
  rw [old.zero_coefficient, new.zero_coefficient]
  exact alongInputs.real p.ordinary p.base old.analytic_at new.analytic_at
    (near.germ calculus test one ok pos ok' old new)

theorem OrdinaryComparison.component {u : Space (U.n + U.k) → Space s}
    {v : Space (E.n + E.k) → Space s} (near : R.OrdinaryComparison p accuracy u v)
    (i : Fin s) : R.OrdinaryComparison p accuracy (fun x => u x i) (fun x => v x i) := by
  obtain ⟨start, d, K, hd, hK, bound⟩ := near
  refine ⟨start, d, K, hd, hK, ?_⟩
  filter_upwards [bound] with a ha x hx fixed
  obtain ⟨good, adm, room, pos, gap⟩ := ha x hx fixed
  exact ⟨good, adm, room, pos, (norm_le_pi_norm (v x - u (p.project x)) i).trans gap⟩

theorem OrdinaryComparison.equations_front (calculus : Packages.FormulaPacketClosure source)
    (test : R.testInputs h hk p pw) (one : 1 ≤ accuracy)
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
  exact OrdinaryComparison.coefficients (f := .base (idx i)) (g := .base (idx' i))
    calculus test one rfl (U.history.positive _) rfl (E.history.positive _) (near.component i) sign

#print axioms openingEquation.first
#print axioms OrdinaryComparison.coefficients
#print axioms OrdinaryComparison.component
#print axioms OrdinaryComparison.equations_front

end LiftRequest
end Hilbert16.CleanRoom
