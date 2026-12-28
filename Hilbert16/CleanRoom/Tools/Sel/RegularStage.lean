import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AssignedReadings
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreshPositions
import Hilbert16.CleanRoom.FreshTypes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RegularPositions
import Hilbert16.CleanRoom.RegularStage
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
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
import Hilbert16.CleanRoom.Tools.Sel.RegularFinish
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.Retest.PrefixSupport
/-! # The common initial coordinates for a regular replacement, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:254–269,310–332,710–724`.  -/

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
  {u z : Space 1} {c : Space l} {operand : PacketFormula d (l + 1) J.m J.k}
  {time slot : ℕ → ℕ} {dim : I.k = O.k} {proj : CommonInputs J I 1}
  {V : Segment X I E} {old : J.Earlier U} {after : U.Earlier D}
  {p : CommonInputs U E R.mode.fresh}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 3200000 in

theorem assignedPrefixSel.regular_stage (calculus : Packages.FormulaPacketClosure source)
    (hc : C.changes[t]? = some (.regular c z u operand))
    (before : C.stage t = U)
    (f : U.Expression) (same : Instruction.absorb f = .absorb operand)
    (enough : 2 ≤ small) (fit : order + accuracy ≤ small)
    (ref : small + pw + 3 ≤ used) (ord : small + (B + 4) + 3 ≤ used)
    (paid : readingBudget pw B used + 2 ≤ budget)
    (lift : R.liftedThroughSel fr V dim time R.ambientReferenceTransverse pw order accuracy t)
    (paired : R.matchesThroughSel fr V O slot pw order accuracy offset t)
    (tests : R.testsThroughSel fr V O pw order accuracy offset t)
    (prev : R.assignedAtSel fr V.earlier V.sameFree old after p proj time slot pw B budget depth)
    (g : E.Expression)
    (admW : Stage.wellFormed E.slots E.anchors g)
    (okW : (E.history.packet g).isSome) (posW : ((E.history.packet g).get okW).Positive)
    (canW : Stage.canStore E.slots E.anchors g okW)
    (charged : R.coveredFormula g)
    (calls : R.carriesCalls V.earlier f g)
    (values_sel : R.pairedValuesSel fr V.earlier V.sameFree p pw B (readingBudget pw B used + 2)
      (U.history.value f) (E.history.value g))
    (uses : ∀ {P : Endpoint source} (F : Segment X I P), R.continuationSel fr F E pw →
      ∀ σ : ℕ → ℕ, (∀ l ≤ U.d, σ l = slot l) →
        R.matchedFormulaSel fr F σ pw order accuracy p f g
          {γ | γ ∈ (f.exposed U.instructions).exponents ∧ exponentOfCoordinates U.m γ < 0}) :
    R.assignedPrefixSel fr pw B order accuracy (t + 1) small := by
  obtain ⟨_, first, enter, swap, _⟩ :=
    Segment.fresh_indices (b₀ := c) (z := z) (u := u) (f := operand)
      (g := Replacement.regularEquation d l J.m J.k) hc rfl
  rw [← same] at first
  obtain ⟨count, base⟩ := Endpoint.origin_before_store (a := C.boundary t) before first enter swap
  obtain ⟨bW, count', base'⟩ := p.last_origin prev.row.2.2.1 count base
  obtain ⟨TU, MU, KU, dU, GU, YU, BU, HU, eqU⟩ := U.present count base
  obtain ⟨TW, MW, KW, dW, GW, YW, BW, HW, eqW⟩ := E.present count' base'
  subst eqU
  subst eqW
  exact assignedPrefixSel.regular_finish calculus HU HW hc before f same enough fit ref ord paid
    lift paired tests prev g admW okW posW canW charged calls values_sel uses

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedPrefixSel.regular_stage
