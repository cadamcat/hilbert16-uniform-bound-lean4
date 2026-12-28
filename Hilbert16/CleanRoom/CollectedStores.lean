import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterOrders
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CollectedStep
import Hilbert16.CleanRoom.CollectedTaylor
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PersistentNames
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SlotExponents
import Hilbert16.CleanRoom.SlotWidthCharges
import Hilbert16.CleanRoom.SpanCosts
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.TableScan
/-! # The stores occurring in a Taylor replay

The shifted prescribed width uses exactly the initial names.
Auxiliary Taylor sums of whole monomials have no negative
exponents. At all other stores an exposed monomial of moderate
order is a product of the fixed generators.
Source: `05-elimination.tex:264–281,283–317,419–423,452–461,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

def replayStore (R : LiftRequest X I L) (u : Instruction) : Prop :=
  R.coveredInstruction u ∨
    (∃ extra, u = .absorb (R.width.formula.map (Fin.castAdd extra) id id id)) ∨
    ∃ (d l M K : ℕ) (f : PacketFormula d l M K), u = .absorb f ∧ f.wholeSum

theorem coveredTable.shifted (calculus : Packages.FormulaPacketClosure source)
    (unit : ∀ δ ∈ (R.width.unit.exposed I.instructions).exponents, R.admissibleOrder δ)
    (h : I.Earlier E) (extra : ℕ) {j : ℕ} (le : I.instructions.length ≤ j)
    (hi : j < E.instructions.length) (prev : R.coveredTable (E.instructions.take j)) :
    R.coveredStep (E.instructions.take j)
      (.absorb (R.width.formula.map (Fin.castAdd extra) id id id)) := by
  apply prev.of_terms
  intro _ γ mem
  rw [Endpoint.instructions, List.length_map] at le hi
  have original := R.width.formula.exposed_map_exponents (ps := I.instructions)
    (Fin.castAdd extra) (fun i => h.named_take _ _ (Nat.le_of_lt_succ i.isLt) le hi.le) mem
  have terms : γ ∈ ((R.width.unit.exposed I.instructions).mul
      (.monomial R.width.exponent)).exponents := original
  exact coveredOrder.prescribed (order_of_width_product calculus unit R.width.strict terms) original

theorem coveredSuffix.of_replay (calculus : Packages.FormulaPacketClosure source)
    (unit : ∀ δ ∈ (R.width.unit.exposed I.instructions).exponents, R.admissibleOrder δ)
    (start : I.Earlier E) (made : ∀ i ∈ E.instructions.drop I.instructions.length, R.replayStore i) :
    R.coveredSuffix E := by
  intro j le u read prev
  have seen : u ∈ E.instructions.drop I.instructions.length := by
    refine List.mem_iff_getElem?.mpr ⟨j - I.instructions.length, ?_⟩
    rw [List.getElem?_drop, Nat.add_sub_cancel' le, read]
  rcases made _ seen with listed | ⟨extra, rfl⟩ | ⟨_, _, _, _, f, rfl, whole⟩
  · exact prev.instruction calculus listed
  · exact prev.shifted calculus unit start extra le (List.getElem?_eq_some_iff.mp read).choose
  exact prev.whole whole

#print axioms coveredTable.shifted
#print axioms coveredSuffix.of_replay

end Hilbert16.CleanRoom.LiftRequest
