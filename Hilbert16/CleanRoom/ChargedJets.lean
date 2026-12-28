import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterOrders
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargedFormula
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PromotionEquationSlot
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScanPositions
import Hilbert16.CleanRoom.Segment
import Hilbert16.Retest.PrefixSupport
/-! # The finite jet list and the explicit replacement equations

Higher Taylor depth only inserts differentiated copies of the
starting formula and powers of the ordinary coordinate. After
storing the width, the equation of the substitution uses only a
base slot, ordinary arguments and constants.
Source: `05-elimination.tex:264–281,310–317,451–462`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r d l M K : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {f : PacketFormula d l M K}

namespace chargedFormula

theorem pow (h : R.chargedFormula f) (j : ℕ) : R.chargedFormula (f.pow j) := by
  induction j with
  | zero => trivial
  | succ j ih => exact ⟨ih, h⟩

theorem iterate (h : R.chargedFormula f) (w : Fin l) (j : ℕ) :
    R.chargedFormula ((PacketFormula.deriv w)^[j] f) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih

theorem reverse (h : R.chargedFormula f) (w : Fin l) (j : ℕ) :
    R.chargedFormula (f.reverseTaylor w j) := by
  induction j with
  | zero => trivial
  | succ j ih =>
    exact ⟨ih, ⟨trivial, pow (f := .mul (.const (-1)) (.ordinary w)) ⟨trivial, trivial⟩ j⟩,
      h.iterate w j⟩

theorem reverse_monomial (w : Fin l) (j : ℕ) {a : Space M}
    (pos : 0 ≤ exponentOfCoordinates M a) :
    R.chargedFormula ((PacketFormula.monomial a : PacketFormula d l M K).reverseTaylor w j) :=
  reverse (f := (.monomial a : PacketFormula d l M K)) (R := R) (admissibleOrder.whole pos) w j

theorem width_equation (R : LiftRequest X I L) (power : ℕ) :
    R.chargedFormula (Replacement.widthEquation d l M K power) :=
  ⟨trivial, trivial, pow (f := .base (Fin.last d)) trivial power, trivial⟩

theorem regular_equation (R : LiftRequest X I L) :
    R.chargedFormula (Replacement.regularEquation d l M K) := ⟨trivial, trivial, trivial⟩

theorem promotion_equation (R : LiftRequest X I L) (sign : Bool) :
    R.chargedFormula (Replacement.promotionEquation d l M K sign) :=
  ⟨trivial, trivial, trivial, trivial⟩

end chargedFormula

theorem reverse_charges (R : LiftRequest X I L) (depth : ℕ) :
    ∀ q ∈ (reverseBlock l d M K depth).flatMap Change.instructions,
      R.chargedInstruction q := by
  intro q hq
  obtain ⟨c, mem, present⟩ := List.mem_flatMap.mp hq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
  obtain rfl := List.mem_singleton.mp present
  exact chargedFormula.reverse (f := .base (Fin.castAdd i.val i)) trivial (Fin.last l) depth

#print axioms chargedFormula.reverse
#print axioms chargedFormula.reverse_monomial
#print axioms chargedFormula.width_equation
#print axioms chargedFormula.promotion_equation
#print axioms reverse_charges

end Hilbert16.CleanRoom.LiftRequest
