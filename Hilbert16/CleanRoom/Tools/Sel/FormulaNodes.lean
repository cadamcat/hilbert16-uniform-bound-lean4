import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.CollectedAdmission
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaNodes
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothAnalytic
import Hilbert16.CleanRoom.Tools.Sel.BothArithmetic
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.CallEvaluation
import Hilbert16.CleanRoom.Tools.Sel.CallMatch
import Hilbert16.CleanRoom.Tools.Sel.ComparedArguments
import Hilbert16.CleanRoom.Tools.Sel.EstimateEquality
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.MatchAnalytic
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # Evaluation after distribution and at an analytic node, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–332,439–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw B o a s loss : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {p : CommonInputs U E R.mode.fresh} {slot : ℕ → ℕ}
  {time : ℕ → ℕ} {h : I.Earlier E} {dim : I.k = E.k}
  {f g : U.Expression} {S : Set (Space U.m)}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem evaluatesSel.distribute (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputsSel fr h dim p pw)
    (many : 2 ≤ ((f.mul g).exposed U.instructions).factorCount)
    (terms : R.evaluatesSel fr h dim p slot pw B order accuracy o a loss
      ((f.mul g).exposed U.instructions).collected S) :
    R.evaluatesSel fr h dim p slot pw B order accuracy o a loss (.mul f g) S := by
  obtain ⟨v, valid, both, uses⟩ := terms
  exact ⟨v, ⟨valid.1, valid.2.1, valid.2.2.distribute⟩, both.congr_old calculus equation test (U.collected_value (f.mul g)),
    fun V hv τ eq => matchedFormulaSel.distribute many (uses V hv τ eq)⟩

set_option maxHeartbeats 2200000 in

theorem evaluatesSel.analytic (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputsSel fr h dim p pw)
    (one : 1 ≤ a) (ho : order ≤ o) (ha : accuracy ≤ a)
    {G : ComplexSpace s → ℂ} {O : Set (ComplexSpace s)}
    {fs : Fin s → U.Expression} {sets : Fin s → Set (Space U.m)} {cost : Fin s → ℕ}
    (adm : Stage.wellFormed U.slots U.anchors (.analytic s G O fs))
    (args : ∀ i, R.evaluatesSel fr h dim p slot pw B order accuracy (o + 1) (a + 1)
      (cost i) (fs i) (sets i)) :
    R.evaluatesSel fr h dim p slot pw B order accuracy o a 0 (.analytic s G O fs) (⋃ i, sets i) := by
  choose gs valid pair uses using args
  obtain ⟨legal, both⟩ := bothEstimatesSel.analytic calculus equation test one adm (fun i => (valid i).1) pair
  refine ⟨.analytic s G O gs, ⟨legal, coveredFormula.analytic (fun i => (valid i).2.1),
    carriesCalls.analytic_sel calculus equation test one legal pair (fun i => (valid i).2.2)⟩, both, ?_⟩
  intro Z V next τ eq
  obtain ⟨⟨t, ordered⟩, tail, W, hk, init, start, stable⟩ := next
  have cmp (i) := (pair i).weaken calculus equation test (ho.trans (Nat.le_succ o))
    (Nat.succ_le_succ ha) (le_refl (cost i))
  have read := bothEstimatesSel.arguments calculus equation test adm legal cmp V hk
    ordered.1 init start tail stable
  have matchCall := bothEstimatesSel.call_match calculus equation test legal cmp V hk
    ordered.1 init start tail stable
  have next' : R.continuationSel fr V E pw := ⟨⟨t, ordered⟩, tail, W, hk, init, start, stable⟩
  exact matchedFormulaSel.analytic (fun i => uses i V next' τ eq) read matchCall

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.evaluatesSel.distribute
#print axioms Hilbert16.CleanRoom.LiftRequest.evaluatesSel.analytic
