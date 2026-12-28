import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticEstimate
import Hilbert16.CleanRoom.AnalyticReplay
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryProjection
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StorableStep
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.PositionCalculation
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
/-! # The real bound and the jet estimates needed to store a replay, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,319–332,474–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw B o a loss : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {dim : I.k = E.k} {time : ℕ → ℕ} {slot : ℕ → ℕ}
  {p : CommonInputs U E R.mode.fresh} {f : U.Expression} {g : E.Expression} {S : Set (Space U.m)}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem bothEstimatesSel.no_loss (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputsSel fr h dim p pw)
    (adm : Stage.wellFormed U.slots U.anchors f)
    (ok : (U.history.packet f).isSome) (pos : ((U.history.packet f).get ok).Positive)
    (both : R.bothEstimatesSel fr h dim p pw B o a loss (U.history.value f) (E.history.value g)) :
    R.bothEstimatesSel fr h dim p pw B o a 0 (U.history.value f) (E.history.value g) := by
  have bound : PacketFormula.BoundedNear U.anchors.point U.b (U.history.value f) :=
    U.history.jet_bounded f ok pos []
  have inside := test.admitted
  obtain ⟨_, _, lim, units, _, room, clock, tr⟩ := test
  refine ⟨⟨both.1.1, CommonInputs.selected_bounded calculus tr room lim units f adm bound⟩, ?_⟩
  intro Z tail fixed x w
  obtain ⟨track, admitted⟩ := fixed.projection tr inside
  obtain ⟨decay, _, _⟩ := equation.current calculus tail
  have weak := equation.current_units calculus tail
  have target := p.ordinary_room_at (pw := B + 4) (u := x) track admitted
    (weak.mono fun _ hi => ⟨hi.1.le, hi.2⟩)
  exact ⟨((both.ordinary_scalar fixed).1),
    CommonInputs.selected_bounded calculus track target decay weak f adm bound⟩

theorem evaluatesSel.storable (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputsSel fr h dim p pw)
    (positive : 1 ≤ a)
    (adm : Stage.wellFormed U.slots U.anchors f)
    (ok : (U.history.packet f).isSome) (pos : ((U.history.packet f).get ok).Positive)
    (computed : R.evaluatesSel fr h dim p slot pw B order accuracy o (a + 1) loss f S) :
    ∃ (g : E.Expression) (_ : Stage.wellFormed E.slots E.anchors g) (_ : R.coveredFormula g) (_ : R.carriesCalls h f g)
      (ok' : (E.history.packet g).isSome) (_ : ((E.history.packet g).get ok').Positive)
      (_ : Stage.canStore E.slots E.anchors g ok'),
      R.bothEstimatesSel fr h dim p pw B o (a + 1) 0 (U.history.value f) (E.history.value g) ∧
      ∀ {Z : Endpoint source} (V : Segment X I Z), R.continuationSel fr V E pw →
        ∀ τ : ℕ → ℕ, (∀ j ≤ U.d, τ j = slot j) → R.matchedFormulaSel fr V τ pw order accuracy p f g S := by
  obtain ⟨g, ⟨valid, charged, calls⟩, both, uses⟩ := computed
  obtain ⟨_, tr⟩ := test.2.2.2.2.2.2
  have ordinary := both.values calculus equation test
  obtain ⟨ok', positive', can⟩ := ordinary.storable calculus equation positive tr test.admitted
    adm ok pos valid
  exact ⟨g, valid, charged, calls, ok', positive', can, both.no_loss calculus equation test adm ok pos, uses⟩

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.bothEstimatesSel.no_loss
#print axioms Hilbert16.CleanRoom.LiftRequest.evaluatesSel.storable
