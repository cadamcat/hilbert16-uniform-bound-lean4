import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.CenterOrders
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CollectedNames
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.HalfExponent
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.Retest.PrefixSupport
/-! # Collected costs and triangular derivative rows

Derivative rows are taken from the fixed matrix of the starting
flag. A row is retained as a generator precisely when it has a
two-sided bound. Every active row of a charged monomial has this
bound by triangularity.
Source: `05-elimination.tex:156–173,283–306,419–423,668–671`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {α β : Space I.m}

theorem inSpan.prescribed (h : R.centerCharge R.width.exponent) : R.inSpan R.width.exponent :=
  seed (by simp [seedList]) h

theorem inSpan.half (h : R.centerCharge (halfExponent R.width.exponent)) :
    R.inSpan (halfExponent R.width.exponent) :=
  seed (by simp [seedList]) h

theorem inSpan.row (h : R.centerCharge α) (seen : β ∈ Factors.rows I.F α) :
    R.inSpan β := by
  refine seed ?_ (h.row seen)
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp seen
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_ofFn.mpr ⟨j, rfl⟩)))

theorem inSpan.width (h : R.centerCharge α) (mem : R.inSpan α)
    (seen : β ∈ Factors.width I.F α) : R.inSpan β := by
  rcases List.mem_cons.mp seen with rfl | cost
  · exact mem
  exact row h cost

theorem coveredOrder.costs (h : R.coveredOrder α) (cost : β ∈ Factors.costs I.F α) :
    R.inSpan β := by
  rw [Factors.costs] at cost
  split at cost
  · next neg =>
    rcases List.mem_cons.mp cost with rfl | seen
    · exact (h.2 (h.1 neg)).neg
    exact inSpan.row (h.1 neg) seen
  · cases cost

theorem coveredOrder.named {j : ℕ} (h : Factors.named I.m I.instructions j = some α)
    (pos : 0 ≤ exponentOfCoordinates I.m α) : R.coveredOrder α :=
  seed (List.mem_append_right _ (Factors.named_mem h)) (admissibleOrder.whole pos)

theorem coveredOrder.prescribed (h : R.admissibleOrder α)
    (seen : α ∈ (R.width.formula.exposed I.instructions).exponents) : R.coveredOrder α :=
  seed (List.mem_append_left _ (List.mem_append_right _ seen)) h

#print axioms inSpan.width
#print axioms coveredOrder.costs
#print axioms coveredOrder.named

end Hilbert16.CleanRoom.LiftRequest
