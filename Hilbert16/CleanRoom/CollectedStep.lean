import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.CenterOrders
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CollectedNames
import Hilbert16.CleanRoom.CollectedTaylor
import Hilbert16.CleanRoom.CollectedTerms
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SpanCosts
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredValues
import Hilbert16.Retest.PrefixSupport
/-! # The table of named monomials at a store

Read the order of every collected exponent before updating
the table. For a whole sum of nonnegative terms there is no
charge and no new pure monomial name.
Source: `05-elimination.tex:264–281,283–317,419–423,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r d l M K : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {ps : List Instruction} {u : Instruction} {f : PacketFormula d l M K}

def coveredTable (R : LiftRequest X I L) (ps : List Instruction) : Prop :=
  Factors.reads R.coveredOrder (Factors.named I.m ps)

def coveredStep (R : LiftRequest X I L) (ps : List Instruction) (u : Instruction) : Prop :=
  R.coveredTable (ps ++ [u]) ∧
  ∀ γ ∈ Factors.charge I.F ps u, R.centerCharge γ ∧ R.inSpan γ

theorem coveredTable.of_terms (prev : R.coveredTable ps)
    (terms : M = I.m → ∀ γ ∈ (f.exposed ps).exponents, R.coveredOrder γ) :
    R.coveredStep ps (.absorb f) := by
  constructor
  · rw [coveredTable, Factors.named_append]
    refine Factors.reads.remembered (u := .absorb f) prev ?_
    intro same
    subst M
    have eq : (fun i => (Factors.named I.m ps i).map
        (fun ν => ν ∘ Fin.cast (rfl : I.m = I.m))) = Factors.named I.m ps := by
      funext i
      cases Factors.named I.m ps i <;> rfl
    rw [eq]
    exact terms rfl
  · intro δ seen
    rw [Factors.charge] at seen
    split at seen
    · next eq =>
      obtain ⟨γ, mem, cost⟩ := List.mem_flatMap.mp seen
      have h := (terms eq γ mem).reindex eq.symm
      exact ⟨h.1.costs cost, h.costs cost⟩
    · cases seen

theorem coveredTable.formula (calculus : Packages.FormulaPacketClosure source)
    (prev : R.coveredTable ps) (paid : R.coveredFormula f) : R.coveredStep ps (.absorb f) := by
  apply prev.of_terms
  intro eq
  subst M
  exact paid calculus _ (fun i => prev i.val)

theorem coveredTable.instruction (calculus : Packages.FormulaPacketClosure source)
    (prev : R.coveredTable ps) (paid : R.coveredInstruction u) : R.coveredStep ps u := by
  cases u with
  | absorb f => exact prev.formula calculus paid
  | _ =>
    constructor
    · rw [coveredTable, Factors.named_append]
      exact prev
    · intro _ h
      cases h

theorem coveredTable.whole (prev : R.coveredTable ps) (whole : f.wholeSum) :
    R.coveredStep ps (.absorb f) := by
  constructor
  · rw [coveredTable, Factors.named_append, List.foldl_cons, List.foldl_nil, Factors.remember]
    split
    · next eq =>
      subst M
      rw [PacketFormula.pureExponent_reindex, (whole _).1]
      intro i γ found
      by_cases last : i = d
      · subst i
        rw [Function.update_self] at found
        contradiction
      rw [Function.update_of_ne last] at found
      exact prev _ _ found
    · exact prev
  · intro δ seen
    rw [Factors.charge] at seen
    split at seen
    · next eq =>
      subst M
      obtain ⟨γ, mem, cost⟩ := List.mem_flatMap.mp seen
      have nn := (whole (Factors.named I.m ps)).2 γ mem
      change δ ∈ Factors.costs I.F γ at cost
      rw [Factors.costs, ite_eq_right nn.not_gt] at cost
      cases cost
    · cases seen

#print axioms coveredTable.of_terms
#print axioms coveredTable.instruction
#print axioms coveredTable.whole

end Hilbert16.CleanRoom.LiftRequest
