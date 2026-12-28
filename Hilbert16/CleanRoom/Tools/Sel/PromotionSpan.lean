import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationPair
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PromotionEquationSlot
import Hilbert16.CleanRoom.PromotionPair
import Hilbert16.CleanRoom.PromotionSpan
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.EquationAt
import Hilbert16.CleanRoom.Tools.Sel.EquationPair
import Hilbert16.CleanRoom.Tools.Sel.IntervalSpan
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The last store before a paired promotion, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:103–135,254–269,310–332,439–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU} {bU : Space (NU + 1)}
  {YU : Fin (dU + 1) → RealPacketField TU GU (NU + 1) bU}
  {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space (NW + 1)}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + 1) bW}
  {BW : PacketRegimeWitness (YW 0).core} {time slot : ℕ → ℕ} {pw budget B depth a : ℕ}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 3200000 in

theorem assignedAtSel.promotion_span {extra : List AnalyticProfile} (calculus : Packages.FormulaPacketClosure source)
    (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    (before : D.atStep (a + 1) = HU.endpoint) (sign : Bool)
    (read : D.instructions[a + 1]? = some (.absorb (Replacement.promotionEquation dU NU MU KU sign)))
    {old : J.Earlier HU.endpoint} {h : I.Earlier E} {step : E.Earlier HW.endpoint} {hk : I.k = KW}
    {after : HU.endpoint.Earlier D}
    {p : CommonInputs HU.endpoint HW.endpoint R.mode.fresh} {proj : CommonInputs J I 1}
    (prev : R.assignedAtSel fr (h.trans step) hk old after p proj time slot pw B budget depth)
    (first : R.intervalSpanSel fr h HW.endpoint slot pw order accuracy a 1 extra)
    (two : 2 ≤ budget) (late : J.d < dU) (assigned : slot dU = dW) :
    ∃ (Y' : Fin (dW + 1 + 1) → RealPacketField TW GW (NW + 1) bW)
      (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
      (tail : E.Earlier H'.endpoint) (time' τ : ℕ → ℕ),
      H'.endpoint.instructions = HW.endpoint.instructions ++
        [.absorb (Replacement.promotionEquation dW NW MW KW sign)] ∧
      (∀ i ≤ dU, τ i = slot i) ∧ τ (dU + 1) = dW + 1 ∧
      R.intervalSpanSel fr h H'.endpoint τ pw order accuracy a 2 extra ∧
      ∃ (old' : J.Earlier (D.atStep (a + 2))) (after' : (D.atStep (a + 2)).Earlier D)
        (p' : CommonInputs (D.atStep (a + 2)) H'.endpoint R.mode.fresh),
        R.assignedAtSel fr (h.trans tail) hk old' after' p' proj time' τ pw B budget depth := by
  have pair := EquationPair.promotion HU HW prev.row.2.2.1 late assigned sign
  obtain ⟨adm, ok, pos, can, τ, agree, last, size, stored, next⟩ :=
    assignedAtSel.equation_store calculus prev two before read pair order accuracy
  let g := Replacement.promotionEquation dW NW MW KW sign
  let W := HW.absorb g adm ok pos can
  let close := (HW.storeSegment g adm ok pos can).earlier
  refine ⟨_, _, W, step.trans close, time ∘ HW.endpoint.indexAt W.endpoint close, τ,
    HW.absorb_instructions g adm ok pos can, agree, last, ?_, next⟩
  refine first.append stored ?_ ?_
  · rw [before]
    exact agree
  · rw [before, size]
    exact Nat.le_succ _

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedAtSel.promotion_span
