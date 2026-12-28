import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.ChargePosition
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.DivisorProduct
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExecutedStore
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PositionStore
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReverseExponents
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SlotOrder
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedSlots
import Hilbert16.CleanRoom.Tools.Sel.AssignedStore
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.InteriorPowers
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.SlotOrder
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.Retest.PrefixSupport
/-! # Replaying a store in a structural interval, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–332,439–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw B j N : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {q : Position source (D.n + D.k)}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 3200000 in

theorem assignedAtSel.store (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} (moderate : R.Moderate powers N) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (index : j ≤ C.shape.length) (mem : q ∈ C.interval j)
    (f : q.before.Expression) (store : q.instruction = .absorb f)
    (pw order accuracy small : ℕ) (power : 1 ≤ pw) :
    ∃ required ≥ small, ∀ {E : Endpoint source} {h : I.Earlier E} {dim : I.k = E.k} {time : ℕ → ℕ}
        {p : CommonInputs q.before E R.mode.fresh} {old : J.Earlier q.before}
        {after : q.before.Earlier D} {proj : CommonInputs J I 1} {budget depth : ℕ} {slot : ℕ → ℕ},
      required ≤ budget →
      R.assignedAtSel fr h dim old after p proj time slot pw B budget depth →
      ∃ (g : E.Expression) (admW : Stage.wellFormed E.slots E.anchors g)
        (okW : (E.history.packet g).isSome) (posW : ((E.history.packet g).get okW).Positive)
        (canW : Stage.canStore E.slots E.anchors g okW) (τ : ℕ → ℕ),
        (∀ l ≤ q.before.d, τ l = slot l) ∧ τ (q.before.d + 1) = E.d + 1 ∧
        R.carriesCalls h f g ∧
        (∀ {Z : Endpoint source} (V : Segment X I Z), R.continuationSel fr V E pw →
          ∀ σ : ℕ → ℕ, (∀ l ≤ q.before.d + 1, σ l = τ l) →
            R.matchedFormulaSel fr V σ pw order accuracy p f g
              {γ | γ ∈ (f.exposed q.before.instructions).exponents ∧
                exponentOfCoordinates q.before.m γ < 0}) ∧
        let W := (E.history.absorb g admW okW posW canW).endpoint
        let step := (E.history.storeSegment g admW okW posW canW).earlier
        let U := D.atStep (q.before.path.length + 1)
        ∃ (old' : J.Earlier U) (after' : U.Earlier D) (p' : CommonInputs U W R.mode.fresh),
          R.assignedAtSel fr (h.trans step) dim old' after' p' proj (time ∘ E.indexAt W step)
            τ pw B small depth := by
  obtain ⟨required, le, next⟩ := storage_request_sel (fr := fr) calculus moderate low index mem f store
    pw order accuracy small power
  refine ⟨required, le, ?_⟩
  intro E h dim time p old after proj budget depth slot big prev
  obtain ⟨g, admW, charged, calls, okW, posW, canW, values_sel, uses⟩ :=
    next big prev.reserve prev.row h.current.choose.symm prev.inside prev.equation
      prev.stored prev.inverse prev.ordinary prev.assigned
  obtain ⟨τ, strict, kept, last⟩ := extend_slots prev.mono (prev.assigned.bound prev.stored)
  refine ⟨g, admW, okW, posW, canW, τ, kept, last, calls, ?_, ?_⟩
  · intro Z V final σ agree
    exact uses V final σ (fun l hl => (agree l (by omega)).trans (kept l hl))
  · obtain ⟨adm, ok, pos, can, eq⟩ :=
      Endpoint.stored_at_position q (Segment.interval_path mem).1 f store
    have later : (q.before.history.absorb f adm ok pos can).endpoint.Earlier D := by
      rw [eq]
      exact D.atStep_earlier _
    dsimp only
    rw [← eq]
    exact ⟨_, later, _, assignedAtSel.append q.before.history E.history f adm ok pos can
      g admW okW posW canW calculus (le.trans big) (after := later) prev strict kept last charged values_sel⟩

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedAtSel.store
