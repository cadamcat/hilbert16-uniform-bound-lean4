import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.BothAnalytic
import Hilbert16.CleanRoom.BothArithmetic
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.CallMatch
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.CollectedAdmission
import Hilbert16.CleanRoom.ComparedArguments
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EstimateEquality
import Hilbert16.CleanRoom.FormulaStep
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.MatchAnalytic
import Hilbert16.CleanRoom.MatchSyntax
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
/-! # Evaluation after distribution and at an analytic node

The arguments of an analytic expression are evaluated first on
the independent inputs. The comparisons are weakened to the
requested orders only after the common operation has been formed.
Exact distribution preserves the entire comparison on the old room.
Source: `05-elimination.tex:264–332,439–493`. -/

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

theorem evaluates.distribute (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputs h dim p pw)
    (many : 2 ≤ ((f.mul g).exposed U.instructions).factorCount)
    (terms : R.evaluates h dim p slot pw B order accuracy o a loss
      ((f.mul g).exposed U.instructions).collected S) :
    R.evaluates h dim p slot pw B order accuracy o a loss (.mul f g) S := by
  obtain ⟨v, valid, both, uses⟩ := terms
  exact ⟨v, ⟨valid.1, valid.2.1, valid.2.2.distribute⟩, both.congr_old calculus equation test (U.collected_value (f.mul g)),
    fun V hv τ eq => matchedFormula.distribute many (uses V hv τ eq)⟩

set_option maxHeartbeats 2200000 in
theorem evaluates.analytic (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputs h dim p pw)
    (one : 1 ≤ a) (ho : order ≤ o) (ha : accuracy ≤ a)
    {G : ComplexSpace s → ℂ} {O : Set (ComplexSpace s)}
    {fs : Fin s → U.Expression} {sets : Fin s → Set (Space U.m)} {cost : Fin s → ℕ}
    (adm : Stage.wellFormed U.slots U.anchors (.analytic s G O fs))
    (args : ∀ i, R.evaluates h dim p slot pw B order accuracy (o + 1) (a + 1)
      (cost i) (fs i) (sets i)) :
    R.evaluates h dim p slot pw B order accuracy o a 0 (.analytic s G O fs) (⋃ i, sets i) := by
  choose gs valid pair uses using args
  obtain ⟨legal, both⟩ := bothEstimates.analytic calculus equation test one adm (fun i => (valid i).1) pair
  refine ⟨.analytic s G O gs, ⟨legal, coveredFormula.analytic (fun i => (valid i).2.1),
    carriesCalls.analytic calculus equation test one legal pair (fun i => (valid i).2.2)⟩, both, ?_⟩
  intro Z V next τ eq
  obtain ⟨⟨t, ordered⟩, tail, W, hk, init, start, stable⟩ := next
  have cmp (i) := (pair i).weaken calculus equation test (ho.trans (Nat.le_succ o))
    (Nat.succ_le_succ ha) (le_refl (cost i))
  have read := bothEstimates.arguments calculus equation test adm legal cmp V hk
    ordered.1 init start tail stable
  have matchCall := bothEstimates.call_match calculus equation test legal cmp V hk
    ordered.1 init start tail stable
  have next' : R.continuation V E pw := ⟨⟨t, ordered⟩, tail, W, hk, init, start, stable⟩
  exact matchedFormula.analytic (fun i => uses i V next' τ eq) read matchCall

#print axioms evaluates.distribute
#print axioms evaluates.analytic

end Hilbert16.CleanRoom.LiftRequest
