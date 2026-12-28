import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticReplay
import Hilbert16.CleanRoom.AssignedAt
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.BothArithmetic
import Hilbert16.CleanRoom.BothCoordinate
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationPair
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackedRegime
/-! # Evaluation of a polynomial replacement equation

The values and jets of the assigned operand are already
bounded on both sets of independent inputs. Their powers
and products have the same finite comparison order.
Source: `05-elimination.tex:254–269,319–332,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest.EquationPair

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw B budget depth : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D U W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {p : CommonInputs U W R.mode.fresh} {slot time : ℕ → ℕ} {f : U.Expression} {g : W.Expression}
  {h : I.Earlier W} {hk : I.k = W.k} {old : J.Earlier U} {after : U.Earlier D}
  {proj : CommonInputs J I 1}

theorem values (eq : R.EquationPair p slot f g)
    (calculus : Packages.FormulaPacketClosure source)
    (prev : R.assignedAt h hk old after p proj time slot pw B budget depth) :
    R.pairedValues h hk p pw B budget (U.history.value f) (W.history.value g) := by
  have test := prev.row.test_inputs prev.power
  intro o a fit
  induction eq with
  | @base i j late read =>
    obtain ⟨l, same, estimates⟩ := prev.assigned.2 i late
    obtain rfl : j = l := Fin.ext (read.symm.trans same)
    exact estimates o a fit
  | ordinary i => exact bothEstimates.coordinate calculus prev.equation test i
  | const c => exact bothEstimates.const calculus prev.equation test c
  | add _ _ left right => exact left.add calculus prev.equation test right
  | mul _ _ left right =>
    exact bothEstimates.mul (accuracy := a) (b₁ := 0) (b₂ := 0)
      calculus prev.equation test left right

theorem storable (eq : R.EquationPair p slot f g)
    (calculus : Packages.FormulaPacketClosure source)
    (prev : R.assignedAt h hk old after p proj time slot pw B budget depth)
    (two : 2 ≤ budget) (valid : Stage.wellFormed U.slots U.anchors f)
    (ok : (U.history.packet f).isSome) (pos : ((U.history.packet f).get ok).Positive) :
    ∃ (ok' : (W.history.packet g).isSome) (_ : ((W.history.packet g).get ok').Positive),
      Stage.canStore W.slots W.anchors g ok' := by
  have test := prev.row.test_inputs prev.power
  obtain ⟨_, tr⟩ := test.2.2.2.2.2.2
  have near := (eq.values calculus prev 0 (1 + 1) two).values calculus prev.equation test
  exact near.storable calculus prev.equation le_rfl tr test.admitted valid ok pos eq.plain.2

#print axioms values
#print axioms storable

end Hilbert16.CleanRoom.LiftRequest.EquationPair
