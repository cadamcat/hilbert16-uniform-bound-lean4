import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.ChargePosition
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.DivisorProduct
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LeafBudget
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PositionCalculation
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReverseExponents
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothArithmetic
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.InteriorPowers
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.PositionCalculation
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.Sel.StorableStep
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.Retest.PrefixSupport
/-! # The assigned values before a scalar store, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,307–332,439–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw B j N : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {q : Position source (D.n + D.k)}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

def pairedValuesSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (h : I.Earlier E) (dim : I.k = E.k)
    (p : CommonInputs U E R.mode.fresh) (pw B budget : ℕ)
    (u : Space (U.n + U.k) → ℝ) (v : Space (E.n + E.k) → ℝ) : Prop :=
  ∀ o a, o + a ≤ budget → R.bothEstimatesSel fr h dim p pw B o a 0 u v

def assignedSlotsSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (h : I.Earlier E) (dim : I.k = E.k)
    (p : CommonInputs U E R.mode.fresh) (slot : ℕ → ℕ) (pw B budget : ℕ) : Prop :=
  (∀ l ≤ J.d, slot l = I.d + 1 + l) ∧
  ∀ i : Fin (U.d + 1), J.d < i.val →
    ∃ l : Fin (E.d + 1), slot i.val = l.val ∧
      R.pairedValuesSel fr h dim p pw B budget (U.slots i).value (E.slots l).value

set_option maxHeartbeats 2600000 in

theorem storage_request_sel (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} (moderate : R.Moderate powers N) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (index : j ≤ C.shape.length) (mem : q ∈ C.interval j)
    (f : q.before.Expression) (store : q.instruction = .absorb f)
    (pw order accuracy small : ℕ) (power : 1 ≤ pw) :
    ∃ required ≥ small, ∀ {E : Endpoint source} {h : I.Earlier E} {dim : I.k = E.k} {time : ℕ → ℕ}
        {p : CommonInputs q.before E R.mode.fresh} {old : J.Earlier q.before}
        {after : q.before.Earlier D} {proj : CommonInputs J I 1}
        {cnt budget depth : ℕ} {γs : Fin cnt → Space q.before.m} {slot : ℕ → ℕ},
      required ≤ budget → budget ≤ depth →
      R.comparedAtSel fr h dim old after p proj time R.ambientReferenceTransverse pw budget γs →
      I.m = E.m → R.interiorPowersSel fr h dim pw → R.openingEquation h time →
      R.storedReverse h depth C.reverseExponents.get →
        R.storedProduct h depth C.reverseExponents.get →
      R.ordinaryBudget h old p proj B budget → R.assignedSlotsSel fr h dim p slot pw B budget →
      ∃ (g : E.Expression) (_ : Stage.wellFormed E.slots E.anchors g) (_ : R.coveredFormula g) (_ : R.carriesCalls h f g)
        (ok : (E.history.packet g).isSome) (_ : ((E.history.packet g).get ok).Positive)
        (_ : Stage.canStore E.slots E.anchors g ok),
        R.pairedValuesSel fr h dim p pw B small (q.before.history.value f) (E.history.value g) ∧
        ∀ {Z : Endpoint source} (V : Segment X I Z), R.continuationSel fr V E pw →
          ∀ τ : ℕ → ℕ, (∀ l ≤ q.before.d, τ l = slot l) →
            R.matchedFormulaSel fr V τ pw order accuracy p f g
              {γ | γ ∈ (f.exposed q.before.instructions).exponents ∧
                exponentOfCoordinates q.before.m γ < 0} := by
  let o := max 1 (max small order)
  let a := max 1 (max small accuracy)
  obtain ⟨height, high, loss, cost, step⟩ := position_calculation_sel (fr := fr) calculus moderate low
    index mem f store pw order accuracy o power (by unfold o; omega) (by unfold o; omega)
  let t := max (a + 1 + cost) (max (pw + 1) (B + 5))
  let need := height + 1 + leafAccuracy B height t
  refine ⟨max small need, le_max_left _ _, ?_⟩
  intro E h dim time p old after proj cnt budget depth γs slot large hd row hm inside equation
    stored saved prior assigned
  have enough : height + 1 + leafAccuracy B height t ≤ budget := (le_max_right _ _).trans large
  have atSlot : height + t ≤ budget := by have := leafAccuracy.ge B height t; omega
  have computed := step (a + 1) (by unfold a; omega) (Nat.succ_pos a)
    (slot := slot) row hm inside equation stored saved t (le_max_left _ _) (by unfold t; omega)
    (by unfold t; omega) enough (by omega) (prior _ _ enough) assigned.1 (by
      intro i later
      obtain ⟨l, same, readings⟩ := assigned.2 i later
      exact ⟨l, same, readings _ _ atSlot⟩)
  obtain ⟨adm, ok, pos⟩ := Endpoint.positive_store (Segment.interval_path mem).1 f store
  have test := row.test_inputs power
  obtain ⟨g, valid, charged, calls, ok', pos', can, both, uses⟩ :=
    computed.storable calculus equation test (le_max_left _ _) adm ok pos
  refine ⟨g, valid, charged, calls, ok', pos', can, ?_, uses⟩
  intro i l fit
  exact both.weaken calculus equation test (by unfold o; omega) (by omega) le_rfl

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.storage_request_sel
