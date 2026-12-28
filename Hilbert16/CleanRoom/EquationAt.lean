import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AssignedAt
import Hilbert16.CleanRoom.BlockStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationPair
import Hilbert16.CleanRoom.EquationValues
import Hilbert16.CleanRoom.ExecutedStore
import Hilbert16.CleanRoom.FormulaStep
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.IntervalSpan
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PlacedCalls
import Hilbert16.CleanRoom.ReplacementPairs
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SingleStore
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StructuralList
/-! # The assigned last scalar before the solve

Use the equation of the replacement itself, with the
same arithmetic and the corresponding input positions.
Storage occurs on its independent arguments. Its slot
is the one selected by the subsequent implicit step.
Source: `05-elimination.tex:254–281,319–332,439–493`. -/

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

theorem EquationPair.no_calls (eq : R.EquationPair p slot f g) :
    f.calls = [] ∧ g.calls = [] := by
  induction eq with
  | base | ordinary | const => exact ⟨rfl, rfl⟩
  | add _ _ h₁ h₂ | mul _ _ h₁ h₂ =>
    simp only [PacketFormula.calls, h₁.1, h₁.2, h₂.1, h₂.2, List.nil_append, and_self]

set_option maxHeartbeats 2400000 in
theorem assignedAt.equation_store (calculus : Packages.FormulaPacketClosure source)
    (prev : R.assignedAt h hk old after p proj time slot pw B budget depth)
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
      R.intervalSpan h W τ pw order accuracy a 1 [] ∧
      ∃ (old' : J.Earlier U') (after' : U'.Earlier D) (p' : CommonInputs U' W R.mode.fresh),
        R.assignedAt (h.trans step) hk old' after' p' proj (time ∘ E.indexAt W step)
          τ pw B budget depth := by
  have item := D.each_store _ _ read
  rw [before] at item
  obtain ⟨adm, ok, pos, _⟩ := item _ rfl
  obtain ⟨okW, posW, canW⟩ := eq.storable calculus prev two adm ok pos
  obtain ⟨τ, kept, last, size, stored, next⟩ :=
    assignedAt.write (order := order) (accuracy := accuracy) calculus prev before read eq.plain.2
      okW posW canW le_rfl eq.charged (eq.values calculus prev)
      (placedCalls.empty eq.no_calls.1 eq.no_calls.2) (fun F _ σ agree => eq.matched F σ agree)
  exact ⟨eq.plain.2, okW, posW, canW, τ, kept, last, size, stored.span, next⟩

#print axioms assignedAt.equation_store

end Hilbert16.CleanRoom.LiftRequest
