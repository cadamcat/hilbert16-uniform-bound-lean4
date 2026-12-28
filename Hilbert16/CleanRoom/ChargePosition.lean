import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargeScan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # The charge at a position of a structural interval

The instructions seen before each store are precisely the
prefix in the factor scan, even inside a block of equations.
Source: `05-elimination.tex:264–269,283–314,452–462,668–671`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {Y J D : Endpoint source}
  {q : Position source (D.n + D.k)} {C : Segment Y J D}

theorem interval_path (mem : q ∈ C.interval a) :
    q ∈ D.path ∧ J.instructions.length ≤ q.before.instructions.length ∧ J.Earlier q.before := by
  obtain ⟨j, _, seen⟩ := List.mem_flatMap.mp mem
  have inside : q ∈ D.path.drop (C.boundary j) := List.mem_of_mem_take seen
  obtain ⟨i, get⟩ := List.mem_iff_getElem?.mp inside
  rw [List.getElem?_drop] at get
  have pos := D.ordered _ _ get
  have low : J.instructions.length ≤ C.boundary j + i :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have old := C.earlier.atStep_after low (List.getElem?_eq_some_iff.mp get).choose.le
  rw [Endpoint.atStep, get] at old
  refine ⟨List.mem_of_getElem? get, ?_, old⟩
  rw [show q.before.instructions.length = q.before.path.length from List.length_map _, pos]
  exact low

theorem interval_charge (mem : q ∈ C.interval a) {γ : Space J.m}
    (charged : γ ∈ Factors.charge J.F q.before.instructions q.instruction) :
    γ ∈ Factors.inventory J.F J.instructions C.changes := by
  obtain ⟨path, le, _⟩ := interval_path mem
  have atq := Endpoint.before_instruction path
  have prior := (Endpoint.before_earlier path).instructions_eq
  rw [← C.expands] at atq prior
  apply Factors.scan_inventory
  refine Factors.charge_at _ _ _ le atq ?_
  rw [show q.before.instructions.length = q.before.path.length from List.length_map _, prior]
  exact charged

theorem interval_inverted (mem : q ∈ C.interval a)
    (same : q.before.m = J.m) (f : PacketFormula (q.before.d + 1) q.before.n q.before.m q.before.k)
    (store : q.instruction = .absorb f) (γ : Space q.before.m)
    (seen : γ ∈ (f.exposed q.before.instructions).exponents)
    (neg : exponentOfCoordinates q.before.m γ < 0) :
    0 < exponentOfCoordinates J.m (-(γ ∘ Fin.cast same.symm)) ∧
    -(γ ∘ Fin.cast same.symm) ∈ Factors.inventory J.F J.instructions C.changes := by
  obtain ⟨pos, charged⟩ := Factors.inverted_charge (F := J.F) same _ f γ seen neg
  exact ⟨pos, interval_charge mem (store.symm ▸ charged)⟩

#print axioms interval_path
#print axioms interval_charge
#print axioms interval_inverted

end Hilbert16.CleanRoom.Segment
