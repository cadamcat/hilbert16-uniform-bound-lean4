import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.CallMatch
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.LogComparison
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.CleanRoom.LogQuotient
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.MatchedSublist
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothAnalytic
import Hilbert16.CleanRoom.Tools.Sel.BothArithmetic
import Hilbert16.CleanRoom.Tools.Sel.BothCoordinate
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.CallMatch
import Hilbert16.CleanRoom.Tools.Sel.ComparedArguments
import Hilbert16.CleanRoom.Tools.Sel.FormulaNodes
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.GeneratorRoom
import Hilbert16.CleanRoom.Tools.Sel.LogArguments
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.PrefixSupport
/-! # Exact matching of the affine log remainder, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:103–115,138–155,254–269,310–332`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw B o a : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {p : CommonInputs U E R.mode.fresh} {V : Segment X I Z} {slot time : ℕ → ℕ}
  {h : I.Earlier E} {hk : I.k = E.k}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 2300000 in

theorem log_comparison_sel (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputsSel fr h hk p pw)
    (c : ℝ) (v : Space U.n) (one : 1 ≤ a) (ho : order ≤ o) (ha : accuracy ≤ a) :
    Stage.wellFormed E.slots E.anchors (p.projectedLog c v) ∧
    R.bothEstimatesSel fr h hk p pw B o a 0 (U.history.value (.logUnit c v))
      (E.history.value (.logUnit c (PacketFormula.pad p.ordinary v))) ∧
    ∀ {Z : Endpoint source} (V : Segment X I Z), R.continuationSel fr V E pw → ∀ slot,
      R.matchedFormulaSel fr V slot pw order accuracy p (.logUnit c v)
        (.logUnit c (PacketFormula.pad p.ordinary v)) ∅ := by
  let s := (PacketFormula.logSupport v).card
  let G := PacketFormula.logOperation c (v ∘ PacketFormula.logInputs v)
  let fs : Fin s → U.Expression := fun i => .ordinary (PacketFormula.logInputs v i)
  let gs : Fin s → E.Expression := fun i => .ordinary (p.ordinary (PacketFormula.logInputs v i))
  have old : Stage.wellFormed U.slots U.anchors (.analytic s G univ fs) :=
    U.log_unit_admissible c v
  have args (i : Fin s) : R.bothEstimatesSel fr h hk p pw B (o + 1) (a + 1) 0
      (U.history.value (fs i)) (E.history.value (gs i)) :=
    bothEstimatesSel.coordinate calculus equation test _
  obtain ⟨valid, both⟩ := bothEstimatesSel.analytic (gs := gs) (loss := fun _ => 0)
    calculus equation test one old (fun _ => trivial) args
  refine ⟨valid, ?_, ?_⟩
  · rw [← Endpoint.projected_log]
    exact both
  intro Z V next slot
  obtain ⟨⟨t, ordered⟩, tail, W, dim, init, start, stable⟩ := next
  have cmp (i) := (args i).weaken calculus equation test (ho.trans (Nat.le_succ o))
    (Nat.succ_le_succ ha) (le_refl 0)
  have read := bothEstimatesSel.arguments (loss := fun _ => 0) calculus equation test old valid cmp V dim
    ordered.1 init start tail stable
  have call := bothEstimatesSel.call_match (loss := fun _ => 0) calculus equation test valid cmp V dim
    ordered.1 init start tail stable
  rw [← p.projectedLog_eq test.2.1]
  refine ⟨⟨.analytic _ read (fun i => .ordinary _)⟩, ?_, ?_, fun _ mem => False.elim mem⟩
  · rw [PacketFormula.log_calls, p.projectedLog_eq test.2.1, PacketFormula.log_calls]
    exact matchedSublist.singleton (callMatchSel.log_pad (p := p) (c := c) (a := v) test.2.1 call)
  · rintro j ⟨_, bad⟩
    exact False.elim bad

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.log_comparison_sel
