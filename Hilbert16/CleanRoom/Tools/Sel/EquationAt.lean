import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationAt
import Hilbert16.CleanRoom.EquationPair
import Hilbert16.CleanRoom.ExecutedStore
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PlacedCalls
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.BlockStores
import Hilbert16.CleanRoom.Tools.Sel.EquationPair
import Hilbert16.CleanRoom.Tools.Sel.EquationValues
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.IntervalSpan
import Hilbert16.CleanRoom.Tools.Sel.SingleStore
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The assigned last scalar before the solve, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:254–281,319–332,439–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw B budget depth a : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D U E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {p : CommonInputs U E R.mode.fresh} {slot time : ℕ → ℕ} {f : U.Expression} {g : E.Expression}
  {h : I.Earlier E} {hk : I.k = E.k} {old : J.Earlier U} {after : U.Earlier D}
  {proj : CommonInputs J I 1}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 2400000 in

theorem assignedAtSel.equation_store (calculus : Packages.FormulaPacketClosure source)
    (prev : R.assignedAtSel fr h hk old after p proj time slot pw B budget depth)
    (two : 2 ≤ budget) (before : D.atStep a = U)
    (read : D.instructions[a]? = some (.absorb f))
    (eq : R.EquationPair p slot f g) (order accuracy : ℕ) :
    ∃ (admW : Stage.wellFormed E.slots E.anchors g)
      (okW : (E.history.packet g).isSome) (posW : ((E.history.packet g).get okW).Positive)
      (canW : Stage.canStore E.slots E.anchors g okW) (τ : ℕ → ℕ),
      let W := (E.history.absorb g admW okW posW canW).endpoint
      let step := (E.history.storeSegment g admW okW posW canW).earlier
      let U' := D.atStep (a + 1)
      (∀ l ≤ U.d, τ l = slot l) ∧ τ (U.d + 1) = E.d + 1 ∧ U'.d = U.d + 1 ∧
      R.intervalSpanSel fr h W τ pw order accuracy a 1 [] ∧
      ∃ (old' : J.Earlier U') (after' : U'.Earlier D) (p' : CommonInputs U' W R.mode.fresh),
        R.assignedAtSel fr (h.trans step) hk old' after' p' proj (time ∘ E.indexAt W step)
          τ pw B budget depth := by
  have item := D.each_store _ _ read
  rw [before] at item
  obtain ⟨adm, ok, pos, _⟩ := item _ rfl
  obtain ⟨okW, posW, canW⟩ := eq.storable_sel calculus prev two adm ok pos
  obtain ⟨τ, kept, last, size, stored, next⟩ :=
    assignedAtSel.write (order := order) (accuracy := accuracy) calculus prev before read eq.plain.2
      okW posW canW le_rfl eq.charged (eq.values_sel calculus prev)
      (placedCalls.empty eq.no_calls.1 eq.no_calls.2) (fun F _ σ agree => eq.matched_sel F σ agree)
  exact ⟨eq.plain.2, okW, posW, canW, τ, kept, last, size, stored.span, next⟩

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedAtSel.equation_store
