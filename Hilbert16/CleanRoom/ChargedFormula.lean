import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.CenterOrders
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.KnownOrder
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.Retest.PrefixSupport
/-! # Charges of a computed scalar

The named monomials of earlier slots have nonnegative
order. After exposing them, the product rule for upper
bounds applies within each arithmetic expression. The
arguments of a jet or an analytic function are checked
again at their own arithmetic boundaries.
Source: `05-elimination.tex:264–281,283–317,451–462`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r M K N d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

def chargedFormula (R : LiftRequest X I L) : PacketFormula d N M K → Prop
  | .base _ | .ordinary _ | .const _ => True
  | .monomial γ => R.admissibleOrder γ
  | .add f g | .mul f g => chargedFormula R f ∧ chargedFormula R g
  | .deriv _ f | .freeDeriv _ f => chargedFormula R f
  | .analytic _ _ _ fs => ∀ i, chargedFormula R (fs i)

namespace chargedFormula

variable {f : PacketFormula d N M K} {γ : Space M}

theorem expose (paid : R.chargedFormula f) (known : ℕ → Option (Space M))
    (ok : ∀ i : Fin d, ∀ ν, known i.val = some ν → 0 ≤ exponentOfCoordinates M ν) :
    R.chargedFormula (f.expose known) := by
  induction f with
  | base i =>
    rw [PacketFormula.expose]
    split
    · next eq => exact admissibleOrder.whole (ok i _ eq)
    · trivial
  | ordinary | const | monomial => exact paid
  | add _ _ left right | mul _ _ left right => exact ⟨left paid.1, right paid.2⟩
  | deriv _ _ prev | freeDeriv _ _ prev => exact prev paid
  | analytic _ _ _ _ prev => exact fun i => prev i (paid i)

theorem products (calculus : Packages.FormulaPacketClosure source)
    (paid : R.chargedFormula f) (s : PacketFormula.ProductTerm d N M K) (mem : s ∈ f.products) :
    R.admissibleOrder s.1 := by
  induction f generalizing s with
  | add _ _ left right =>
    exact (List.mem_append.mp mem).elim (left paid.1 s) (right paid.2 s)
  | mul _ _ left right =>
    obtain ⟨x, hx, found⟩ := List.mem_flatMap.mp mem
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp found
    exact (left paid.1 x hx).add calculus (right paid.2 y hy)
  | monomial ν =>
    obtain rfl := List.mem_singleton.mp mem
    exact paid
  | _ =>
    obtain rfl := List.mem_singleton.mp mem
    exact admissibleOrder.zero

private theorem inside (calculus : Packages.FormulaPacketClosure source)
    (paid : R.chargedFormula f) (mem : γ ∈ f.innerExponents) : R.admissibleOrder γ := by
  induction f with
  | base | ordinary | const | monomial => cases mem
  | add _ _ left right | mul _ _ left right =>
    exact (List.mem_append.mp mem).elim (left paid.1) (right paid.2)
  | deriv _ u prev | freeDeriv _ u prev =>
    rcases List.mem_append.mp mem with outer | inner
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp outer
      exact products (f := u) calculus paid s hs
    · exact prev paid inner
  | analytic _ _ _ fs prev =>
    obtain ⟨xs, listed, seen⟩ := List.mem_flatten.mp mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp listed
    rcases List.mem_append.mp seen with outer | inner
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp outer
      exact products (f := fs i) calculus (paid i) s hs
    · exact prev i (paid i) inner

theorem exponents (calculus : Packages.FormulaPacketClosure source)
    (paid : R.chargedFormula f) (mem : γ ∈ f.exponents) : R.admissibleOrder γ := by
  rcases List.mem_append.mp mem with outer | inner
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp outer
    exact paid.products calculus s hs
  · exact paid.inside calculus inner

theorem charge (calculus : Packages.FormulaPacketClosure source) {g : E.Expression}
    (paid : R.chargedFormula g) (G : FlagSignature M K)
    (β : Space M) (charged : β ∈ Factors.charge G E.instructions (.absorb g)) :
    R.centerCharge β := by
  rw [Factors.charge] at charged
  split at charged
  · next eq =>
    obtain ⟨ν, seen, cost⟩ := List.mem_flatMap.mp charged
    have read := paid.expose _ E.named_order
    exact ((read.exponents calculus seen).reindex eq.symm).costs cost
  · cases charged

#print axioms expose
#print axioms products
#print axioms exponents
#print axioms charge

end chargedFormula

end Hilbert16.CleanRoom.LiftRequest
