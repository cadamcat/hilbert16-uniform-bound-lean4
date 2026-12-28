import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargeScan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CollectedTerms
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorSets
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.KnownOrder
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.Retest.PrefixSupport
/-! # The whole positive operands in the regular coordinate history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Function Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d : ℕ}

namespace PacketFormula

/-- All the exponents read by the even sum are nonnegative if its
base is a whole nonnegative scalar reading. -/
theorem allReadings.center_sum_nonnegative (f : PacketFormula d n m k)
    (read : f.allReadings (fun γ => 0 ≤ exponentOfCoordinates m γ))
    (z : Fin n) (p l q : ℕ) :
    (f.centerSum z p l q).allReadings (fun γ => 0 ≤ exponentOfCoordinates m γ) := by
  let P (γ : Space m) := 0 ≤ exponentOfCoordinates m γ
  have zero : P 0 := by simp [P,exponentOfCoordinates_zero]
  have add (a b : Space m) (ha : P a) (hb : P b) : P (a+b) := by
    unfold P at *
    rw [exponent_sum]
    exact add_nonneg ha hb
  have jets (j : ℕ) : (((PacketFormula.deriv z)^[j]) f).allReadings P := by
    induction j with
    | zero => exact read
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.deriv zero z
  have powers (g : PacketFormula d n m k) (hg : g.allReadings P) (r : ℕ) :
      (g.pow r).allReadings P := by
    induction r with
    | zero => exact .const zero _
    | succ r ih => exact ih.mul hg add
  induction q with
  | zero => exact .const zero _
  | succ q ih => exact ih.add (powers _ (jets q) _)

end PacketFormula

namespace Factors

theorem inventory_structural (F : FlagSignature m k) (ps : List Instruction)
    (cs : List (Change m k)) (structural : ∀ c ∈ cs,c.Structural) :
    inventory F ps cs = scan F ps (cs.flatMap Change.instructions) := by
  induction cs generalizing ps with
  | nil => rfl
  | cons c cs ih =>
    have zero : widthCosts F c = [] := by
      have h := structural c (List.mem_cons_self)
      cases c <;> first | rfl | exact False.elim h
    rw [inventory,change,zero,List.nil_append,List.flatMap_cons,scan_append,
      ih _ (fun c h => structural c (List.mem_cons_of_mem _ h))]

end Factors

variable {T : Type} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

theorem Endpoint.charge_nonnegative_readings (E : Endpoint source)
    (f : E.Expression) (read : f.allReadings (fun γ => 0 ≤ exponentOfCoordinates E.m γ))
    {M K : ℕ} (F : FlagSignature M K) :
    Factors.charge F E.instructions (.absorb f) = [] := by
  simp only [Factors.charge]
  split
  · rename_i eq
    subst M
    have nonneg := read (Factors.named E.m E.instructions) (E.named_order)
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c hc
    obtain ⟨γ,hγ,mem⟩ := List.mem_flatMap.mp hc
    have h := nonneg γ hγ
    have id : γ ∘ Fin.cast (rfl : E.m=E.m) = γ := rfl
    rw [id,Factors.costs,if_neg (not_lt.mpr h)] at mem
    exact List.not_mem_nil mem
  · rfl

#print axioms PacketFormula.allReadings.center_sum_nonnegative
#print axioms Factors.inventory_structural
#print axioms Endpoint.charge_nonnegative_readings

end Hilbert16.CleanRoom
