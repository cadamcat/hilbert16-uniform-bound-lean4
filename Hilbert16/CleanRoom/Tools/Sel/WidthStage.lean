import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AssignedReadings
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreshPositions
import Hilbert16.CleanRoom.FreshTypes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.RegularPositions
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedPrefix
import Hilbert16.CleanRoom.Tools.Sel.AssignedSlots
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.MatchesThrough
import Hilbert16.CleanRoom.Tools.Sel.PrefixTests
import Hilbert16.CleanRoom.Tools.Sel.Relative
import Hilbert16.CleanRoom.Tools.Sel.WidthFinish
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.WidthShape
import Hilbert16.CleanRoom.WidthStage
import Hilbert16.Retest.PrefixSupport
/-! # The initial coordinates of a replayed width change, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:254–269,310–332,345–352,917–926`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw B depth small used budget offset t d l : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {u : Space 1} {a : Space l}
  {time slot : ℕ → ℕ} {dim : I.k = O.k} {proj : CommonInputs J I 1}
  {V : Segment X I E} {old : J.Earlier U} {after : U.Earlier D}
  {p : CommonInputs U E R.mode.fresh}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 3200000 in

theorem assignedPrefixSel.floor_stage (calculus : Packages.FormulaPacketClosure source)
    {c : Change J.m J.k} {floor : ThicknessFloor d l J.m J.k}
    (hc : C.changes[t]? = some c)
    (steps : c.instructions = Replacement.thickness a u floor)
    (form : c.floorShape a u floor)
    (before : C.stage t = U)
    (w : StageWidth U) (same : Instruction.absorb w.formula = .absorb floor.width.formula)
    (exponent : HEq w.exponent floor.width.exponent)
    (enough : 2 ≤ small) (fit : order + accuracy ≤ small)
    (ref : small + pw + 3 ≤ used) (ord : small + (B + 4) + 3 ≤ used)
    (paid : readingBudget pw B used + 2 ≤ budget)
    (lift : R.liftedThroughSel fr V dim time R.ambientReferenceTransverse pw order accuracy t)
    (paired : R.matchesThroughSel fr V O slot pw order accuracy offset t)
    (tests : R.testsThroughSel fr V O pw order accuracy offset t)
    (prev : R.assignedAtSel fr V.earlier V.sameFree old after p proj time slot pw B budget depth)
    (v : StageWidth E) (reg : v.Regular E) (equal : HEq v.exponent w.exponent)
    (charged : R.coveredFormula v.formula)
    (calls : R.carriesCalls V.earlier w.formula v.formula)
    (values_sel : R.pairedValuesSel fr V.earlier V.sameFree p pw B (readingBudget pw B used + 2)
      (w.current U) (v.current E))
    (relative : ∀ {P : Endpoint source} (F : Segment X I P), R.continuationSel fr F E pw →
      R.relativeSel fr F p R.ambientReferenceTransverse pw order accuracy
        (w.current U) v.exponent v.unit)
    (uses : ∀ {P : Endpoint source} (F : Segment X I P), R.continuationSel fr F E pw →
      ∀ σ : ℕ → ℕ, (∀ l ≤ U.d, σ l = slot l) →
        R.matchedFormulaSel fr F σ pw order accuracy p w.formula v.formula
          {γ | γ ∈ (w.formula.exposed U.instructions).exponents ∧
            exponentOfCoordinates U.m γ < 0}) :
    R.assignedPrefixSel fr pw B order accuracy (t + 1) small := by
  obtain ⟨_, first, enter, swap, _⟩ :=
    Segment.fresh_indices (b₀ := a) (z := 0) (u := u) (f := floor.width.formula)
      (g := Replacement.widthEquation d l J.m J.k floor.power) hc steps
  rw [← same] at first
  obtain ⟨count, base⟩ := Endpoint.origin_before_store (a := C.boundary t) before first enter swap
  obtain ⟨bW, count', base'⟩ := p.last_origin prev.row.2.2.1 count base
  obtain ⟨TU, MU, KU, dU, GU, YU, BU, HU, eqU⟩ := U.present count base
  obtain ⟨TW, MW, KW, dW, GW, YW, BW, HW, eqW⟩ := E.present count' base'
  subst eqU
  subst eqW
  exact assignedPrefixSel.floor_finish calculus HU HW hc steps form before w same exponent enough fit ref ord paid
    lift paired tests prev v reg equal charged calls values_sel relative uses

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedPrefixSel.floor_stage
