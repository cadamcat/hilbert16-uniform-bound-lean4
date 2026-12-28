import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.CenterOrders
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CollectedStores
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FinalCharges
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.FixedUnitPower
import Hilbert16.CleanRoom.GeneratedFactor
import Hilbert16.CleanRoom.GeneratedSteps
import Hilbert16.CleanRoom.InteriorPowers
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SlotWidthCharges
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralCharges
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TableScan
/-! # The factors of every change at the selected point

Locate a divisor in the actual instruction list. A newly
written expression uses its paid monomials. The expression
of the prescribed width uses the same slot indices and the
same unit as at the start. The last selection and correction
do not create any further stores.
Source: `05-elimination.tex:264–281,283–332,383–400,419–435,451–462`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {W : Segment X I Z} {old : Powers}

theorem generated.scan (calculus : Packages.FormulaPacketClosure source)
    (unit : ∀ δ ∈ (R.width.unit.exposed I.instructions).exponents, R.admissibleOrder δ)
    (made : R.generated E) {a : Space I.m}
    (mem : a ∈ Factors.scan I.F I.instructions (V.changes.flatMap Change.instructions)) :
    R.generatedFactor a :=
  (coveredSuffix.of_replay calculus unit V.earlier made).scan (V := V) mem

theorem generated.inventory (calculus : Packages.FormulaPacketClosure source)
    (moderate : R.Moderate old order)
    (unit : ∀ δ ∈ (R.width.unit.exposed I.instructions).exponents, R.admissibleOrder δ)
    (made : R.generated E) (ordered : R.orderedThrough V C.changes.length)
    {a : Space I.m} (mem : a ∈ Factors.inventory I.F I.instructions V.changes) :
    R.generatedFactor a := by
  rcases Factors.inventory_cases mem with ⟨c, hc, seen⟩ | item
  · exact ordered.width_factor calculus moderate hc seen
  exact made.scan (V := V) calculus unit item

theorem finalSelection.generated
    (sel : R.finalSelection V W O R.ambientReferenceTransverse pw)
    (made : R.generated E) : R.generated Z := by
  rcases sel.1 with same | appended
  · have eq : Z.instructions = E.instructions := by rw [← W.expands, same, V.expands]
    intro i hi
    rw [eq] at hi
    exact made i hi
  have eq : Z.instructions = E.instructions ++ [.select, .adjust] := by
    rw [← W.expands, appended, List.flatMap_append, ← List.append_assoc, V.expands]
    rfl
  refine made.append V.earlier eq ?_
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> trivial

theorem finalSelection.moderate_output (calculus : Packages.FormulaPacketClosure source)
    (moderate : R.Moderate old order)
    (unit : ∀ δ ∈ (R.width.unit.exposed I.instructions).exponents, R.admissibleOrder δ)
    (sel : R.finalSelection V W O R.ambientReferenceTransverse pw)
    (start : O.Earlier E) (tail : E.Earlier Z)
    (powers : R.interiorPowers V.earlier V.sameFree pw)
    (made : R.generated E) : moderateOutput W R.ambientReferenceTransverse := by
  apply (W.chargesAtHits_iff _).mp
  intro γ charged
  apply sel.charge start tail powers
  exact ((sel.generated made).inventory calculus moderate unit sel.2.1 charged).1

#print axioms generated.inventory
#print axioms generated.scan
#print axioms finalSelection.generated
#print axioms finalSelection.moderate_output

end Hilbert16.CleanRoom.LiftRequest
