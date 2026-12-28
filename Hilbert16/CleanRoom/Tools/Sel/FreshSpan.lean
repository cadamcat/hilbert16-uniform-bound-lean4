import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationPair
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreshSpan
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReplacementPairs
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.EquationAt
import Hilbert16.CleanRoom.Tools.Sel.FreshMiddle
import Hilbert16.CleanRoom.Tools.Sel.IntervalSpan
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The interchange and the equation after the first store, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:254–281,319–332,439–493,710–724,917–926`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {u z : Space 1}
  {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {YU : Fin (dU + 1) → RealPacketField TU GU (NU + 1) (Fin.append bU z)}
  {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + 1) (Fin.append bW z)}
  {BW : PacketRegimeWitness (YW 0).core} {time slot : ℕ → ℕ} {pw budget B depth a : ℕ}
  {f : PacketFormula (dU + 1) (NU + 2) MU KU}
  {g : PacketFormula (dW + 1) (NW + 2) MW KW}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 4500000 in

theorem assignedAtSel.fresh_span (calculus : Packages.FormulaPacketClosure source)
    (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    (before : D.atStep (a + 1) = HU.endpoint)
    (enter : D.instructions[a + 1]? = some (.passive u))
    (swap : D.instructions[a + 2]? = some (.affine (Fin.append (Fin.append bU z) u)
      (Fin.append (Fin.append bU u) z) (Replacement.swap NU)))
    (read : D.instructions[a + 3]? = some (.absorb f))
    (form : (f = Replacement.regularEquation dU NU MU KU ∧ g = Replacement.regularEquation dW NW MW KW) ∨
      ∃ l, f = Replacement.widthEquation dU NU MU KU l ∧ g = Replacement.widthEquation dW NW MW KW l)
    {old : J.Earlier HU.endpoint} {h : I.Earlier E} {step : E.Earlier HW.endpoint} {hk : I.k = KW}
    {after : HU.endpoint.Earlier D}
    {p : CommonInputs HU.endpoint HW.endpoint R.mode.fresh} {proj : CommonInputs J I 1}
    (prev : R.assignedAtSel fr (h.trans step) hk old after p proj time slot pw B (budget + 2) depth)
    (first : R.intervalSpanSel fr h HW.endpoint slot pw order accuracy a 1 [])
    (two : 2 ≤ budget) (late : J.d < dU) (assigned : slot dU = dW) :
    ∃ (Y' : Fin (dW + 1 + 1) → RealPacketField TW GW (NW + 1 + 1) (Fin.append (Fin.append bW u) z))
      (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
      (tail : E.Earlier H'.endpoint) (time' τ : ℕ → ℕ),
      H'.endpoint.instructions = HW.endpoint.instructions ++
        [.passive u, .affine (Fin.append (Fin.append bW z) u)
          (Fin.append (Fin.append bW u) z) (Replacement.swap NW), .absorb g] ∧
      (∀ i ≤ dU, τ i = slot i) ∧ τ (dU + 1) = dW + 1 ∧
      R.intervalSpanSel fr h H'.endpoint τ pw order accuracy a 4 [] ∧
      ∃ (old' : J.Earlier (D.atStep (a + 4))) (after' : (D.atStep (a + 4)).Earlier D)
        (p' : CommonInputs (D.atStep (a + 4)) H'.endpoint R.mode.fresh),
        R.assignedAtSel fr (h.trans tail) hk old' after' p' proj time' τ pw B budget depth := by
  obtain ⟨Y₁, B₁, H₁, h₁, path, stable, Y₀, B₀, H₀, endEq, old₀, after₀, p₀, row⟩ :=
    assignedAtSel.insert_swap calculus HU HW before enter swap prev
  have middle : R.intervalSpanSel fr (h.trans step) H₁.endpoint slot pw order accuracy (a + 1) 2 [] :=
    intervalSpanSel.moves enter swap h₁ path stable
  have prior : R.intervalSpanSel fr h H₁.endpoint slot pw order accuracy a 3 [] :=
    first.append middle (fun _ _ => rfl) (by rw [before, endEq]; exact le_rfl)
  have pair : R.EquationPair p₀ slot f g := by
    rcases form with ⟨rfl, rfl⟩ | ⟨l, rfl, rfl⟩
    · exact EquationPair.regular H₀ H₁ row.row.2.2.1 late assigned
    · exact EquationPair.width H₀ H₁ row.row.2.2.1 late assigned l
  obtain ⟨adm, ok, pos, can, τ, agree, last, size, stored, next⟩ :=
    assignedAtSel.equation_store calculus row two endEq read pair order accuracy
  let W := H₁.absorb g adm ok pos can
  let close := (H₁.storeSegment g adm ok pos can).earlier
  refine ⟨_, _, W, (step.trans h₁).trans close, time ∘ H₁.endpoint.indexAt W.endpoint close, τ,
    ?_, agree, last, ?_, next⟩
  · have wrote : W.endpoint.instructions = H₁.endpoint.instructions ++ [.absorb g] :=
      H₁.absorb_instructions g adm ok pos can
    rw [wrote, path, List.append_assoc]
    rfl
  · refine prior.append stored ?_ ?_
    · rw [endEq]
      exact agree
    · rw [endEq, size]
      exact Nat.le_succ _

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedAtSel.fresh_span
