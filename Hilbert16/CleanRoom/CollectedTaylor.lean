import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CollectedTerms
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.FactorSets
import Hilbert16.CleanRoom.FormulaMapReverse
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.Retest.PrefixSupport
/-! # Collected exponents in the initial Taylor sums

The Taylor list for a positive monomial introduces no
division. The sum does not name a pure monomial even at
depth zero. For an original slot, each reading before a jet
uses only its already known exponent.
Source: `05-elimination.tex:264–281,283–293,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d : ℕ}

namespace PacketFormula

variable {P : Space m → Prop} {f : PacketFormula d n m k}

theorem allReadings.reverse (h : f.allReadings P) (zero : P 0)
    (sum : ∀ a b, P a → P b → P (a + b)) (w : Fin n) (depth : ℕ) :
    (f.reverseTaylor w depth).allReadings P := by
  let v : PacketFormula d n m k := .mul (.const (-1)) (.ordinary w)
  have scalar : v.allReadings P := (allReadings.const zero _).mul (.ordinary zero w) sum
  have power (j : ℕ) : (v.pow j).allReadings P := by
    induction j with
    | zero => exact .const zero _
    | succ j ih => exact ih.mul scalar sum
  have jet (j : ℕ) : (((PacketFormula.deriv w)^[j]) f).allReadings P := by
    induction j with
    | zero => exact h
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.deriv zero w
  induction depth with
  | zero => exact .const zero _
  | succ j ih => exact ih.add (((allReadings.const zero _).mul (power j) sum).mul (jet j) sum)

theorem expose_reverse_monomial (γ : Space m) (w : Fin n) (depth : ℕ)
    (table : ℕ → Option (Space m)) :
    (((monomial γ : PacketFormula d n m k).reverseTaylor w depth).expose table) =
      (monomial γ).reverseTaylor w depth := by
  let v : PacketFormula d n m k := .mul (.const (-1)) (.ordinary w)
  have power (j : ℕ) : (v.pow j).expose table = v.pow j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow, expose, ih]; rfl
  let f : PacketFormula d n m k := .monomial γ
  have jet (j : ℕ) : (((PacketFormula.deriv w)^[j]) f).expose table =
      ((PacketFormula.deriv w)^[j]) f := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', expose, ih]
  induction depth with
  | zero => rfl
  | succ j ih =>
    change (f.reverseTaylor w (j + 1)).expose table = _
    rw [reverseTaylor, expose, show (f.reverseTaylor w j).expose table = _ from ih, expose, expose,
      power j, jet j]
    rfl

def wholeSum (f : PacketFormula d n m k) : Prop :=
  ∀ table, f.pureExponent table = none ∧
    f.allTerms (fun γ => 0 ≤ exponentOfCoordinates m γ) table

theorem wholeSum.reverse_monomial (γ : Space m) (pos : 0 ≤ exponentOfCoordinates m γ)
    (w : Fin n) (depth : ℕ) :
    wholeSum ((monomial γ : PacketFormula d n m k).reverseTaylor w depth) := by
  let f : PacketFormula d n m k := .monomial γ
  have start : f.allReadings (fun a => 0 ≤ exponentOfCoordinates m a) := .monomial pos
  have all := start.reverse (exponentOfCoordinates_zero m).ge
    (fun a b ha hb => by rw [exponent_sum]; exact add_nonneg ha hb) w depth
  intro table
  constructor
  · cases depth <;> rfl
  · intro ν seen
    apply all (fun _ => none) (by intros; contradiction) ν
    rw [expose_reverse_monomial] at seen
    rw [expose_reverse_monomial]
    exact seen

#print axioms allReadings.reverse
#print axioms wholeSum.reverse_monomial

end PacketFormula

namespace LiftRequest

variable {T : Type} {e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

theorem coveredFormula.reverse {l M K : ℕ} {f : PacketFormula d l M K}
    (h : R.coveredFormula f) (w : Fin l) (depth : ℕ) : R.coveredFormula (f.reverseTaylor w depth) :=
  fun calculus => (h calculus).reverse coveredOrder.zero (fun _ _ => coveredOrder.add calculus) w depth

theorem covered_reverse_block (R : LiftRequest X I L) {l M K : ℕ} (depth : ℕ) :
    ∀ q ∈ (reverseBlock l d M K depth).flatMap Change.instructions, R.coveredInstruction q := by
  intro q hq
  obtain ⟨c, mem, present⟩ := List.mem_flatMap.mp hq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
  obtain rfl := List.mem_singleton.mp present
  exact coveredFormula.reverse (f := .base (Fin.castAdd i.val i)) .base (Fin.last l) depth

#print axioms covered_reverse_block

end LiftRequest
end Hilbert16.CleanRoom
