import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.CenterOrders
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.PersistentNames
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SlotExponents
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.WidthTerms
import Hilbert16.Retest.PrefixSupport
/-! # The shifted width after the auxiliary stores

The slot embedding preserves the complete list of negative
orders of the unit. The width adds its own exponent to every
outer term. Terms in independent arguments keep their old charge.
Source: `05-elimination.tex:264–281,283–306,452–461,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r d l M K : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

theorem order_of_width_product (calculus : Packages.FormulaPacketClosure source)
    {g : PacketFormula d l M K} {γ β : Space M}
    (unit : ∀ δ ∈ g.exponents, R.admissibleOrder δ)
    (strict : 0 < exponentOfCoordinates M γ) (seen : β ∈ (g.mul (.monomial γ)).exponents) :
    R.admissibleOrder β := by
  rcases PacketFormula.width_exponents.mp seen with ⟨δ, outer, rfl⟩ | inner
  · exact admissibleOrder.add calculus (unit δ (List.mem_append_left _ outer))
      (admissibleOrder.whole strict.le)
  exact unit _ (List.mem_append_right _ inner)

theorem shifted_width_charge (calculus : Packages.FormulaPacketClosure source)
    (v : StageWidth I) (unit : ∀ δ ∈ (v.unit.exposed I.instructions).exponents, R.admissibleOrder δ)
    (h : I.Earlier E) (extra : ℕ) {a : Space I.m}
    (seen : a ∈ Factors.charge I.F E.instructions
      (.absorb (v.formula.map (Fin.castAdd extra) id id id))) : R.centerCharge a := by
  rw [Factors.charge, dite_eq_left rfl] at seen
  obtain ⟨γ, mem, cost⟩ := List.mem_flatMap.mp seen
  have original := v.formula.exposed_map_exponents (ps := I.instructions)
    (Fin.castAdd extra) (fun i => h.named_at _ _ (Nat.le_of_lt_succ i.isLt)) mem
  have terms : γ ∈ ((v.unit.exposed I.instructions).mul (.monomial v.exponent)).exponents :=
    original
  exact (order_of_width_product calculus unit v.strict terms).costs cost

#print axioms order_of_width_product
#print axioms shifted_width_charge

end Hilbert16.CleanRoom.LiftRequest
