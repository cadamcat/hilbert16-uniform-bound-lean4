import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.BoundedSums
import Hilbert16.CleanRoom.CallMatch
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrectionBound
import Hilbert16.CleanRoom.CorrectionProduct
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.MatchedSublist
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrdinaryAdmission
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RegularFactorRoom
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothArithmetic
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.CallMatch
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.WidthCorrection
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.WidthReassemble
import Hilbert16.Retest.PrefixSupport
/-! # Reassembling the multiplier and the positive monomial, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,283–317,439–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw B a o : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {hk : I.k = E.k} {time slot : ℕ → ℕ}
  {p : CommonInputs U E R.mode.fresh} {V : Segment X I Z} {γ : Space U.m} {ν : Space E.m}
  {w : StageWidth U} {S : Set (Space U.m)} {f : U.Expression} {g G : E.Expression}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem matchedFormulaSel.width (previous : R.matchedFormulaSel fr V slot pw order accuracy p f g S)
    (strict : 0 < exponentOfCoordinates U.m γ)
    (correct : R.correctsSel fr V R.ambientReferenceTransverse pw order accuracy p γ ν G) :
    R.matchedFormulaSel fr V slot pw order accuracy p (.mul f (.monomial γ))
      (.mul (.mul g G) (.monomial ν)) S := by
  refine ⟨⟨.correctedWidth (.inr strict) correct previous.1.some⟩,
    ?_, ?_, ?_⟩
  · simpa only [PacketFormula.calls, List.append_nil] using
      previous.2.1.append (matchedSublist.nil _ G.calls)
  · intro j read unnamed
    exact .inl (.inl (previous.2.2.1 j (Or.resolve_right read (fun h => h)) unnamed))
  · exact previous.factor (fun _ hx => List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_append_left _ hx))))

theorem bothEstimatesSel.regular_width (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputsSel fr h hk p pw)
    (reg : w.Regular U) (adm : Stage.wellFormed E.slots E.anchors g)
    (strict : 0 < exponentOfCoordinates E.m ν)
    (correction_sel : Correction E (some G)) (two : 2 ≤ a)
    (unit : R.bothEstimatesSel fr h hk p pw B o a 0 (U.history.value w.unit) (E.history.value g)) :
    Width.Regular E ⟨ν, strict, .mul g G⟩ := by
  obtain ⟨d, hd, limit⟩ := reg.2.2
  have cmp := (unit.weaken calculus equation test le_rfl two le_rfl).values
    (accuracy := 1) calculus equation test
  obtain ⟨_, track⟩ := test.2.2.2.2.2.2
  obtain ⟨bound, lim⟩ := cmp.transfer calculus equation le_rfl track test.admitted w.unit reg.1 reg.2.1 limit
  have endLimit := lim.mul correction_sel.tendsto_one
  rw [mul_one] at endLimit
  have ready := correction_sel.regular ν strict
  exact ⟨⟨adm, correction_sel.formed⟩, bound.mul ready.2.1, d, hd, endLimit⟩

theorem bothEstimatesSel.width_product (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputsSel fr h hk p pw)
    (unit : R.bothEstimatesSel fr h hk p pw B o a 0 (U.history.value f) (E.history.value g))
    (factor : R.bothEstimatesSel fr h hk p pw B o a 0 (U.history.value (.monomial γ))
      (E.history.value (G.mul (.monomial ν)))) :
    R.bothEstimatesSel fr h hk p pw B o a 0 (U.history.value (f.mul (.monomial γ)))
      (E.history.value ((g.mul G).mul (.monomial ν))) := by
  have assoc : E.history.value ((g.mul G).mul (.monomial ν)) =
      (fun x => E.history.value g x * E.history.value (G.mul (.monomial ν)) x) :=
    funext fun _ => mul_assoc _ _ _
  rw [assoc]
  exact bothEstimatesSel.mul (accuracy := a) (b₁ := 0) (b₂ := 0) calculus equation test unit factor

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.matchedFormulaSel.width
#print axioms Hilbert16.CleanRoom.LiftRequest.bothEstimatesSel.regular_width
#print axioms Hilbert16.CleanRoom.LiftRequest.bothEstimatesSel.width_product
