import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExecutedStore
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.IntervalCover
import Hilbert16.CleanRoom.PositionSlice
import Hilbert16.CleanRoom.PromotionEquationSlot
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TubeAt
import Hilbert16.CleanRoom.WidthPositions
import Hilbert16.CleanRoom.WrittenSlot
/-! # The width, equation and solve of a promotion

The two consecutive stores do not move any input.
Read the origin of the final variable from the solve
and the arity of its width from the first instruction.
Source: `05-elimination.tex:103–135,254–269,310–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k a t d l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {Y J D : Endpoint source}
  {C : Segment Y J D} {b₀ : Space l} {p : Promotion l J.m J.k}
  {v : Option (PacketFormula d (l + 1) J.m J.k)}

theorem Segment.promotion_indices (hc : C.changes[t]? = some (.promotion d b₀ p v)) :
    let i := C.boundary t
    D.instructions[i]? = some (.absorb (p.width.corrected v).formula) ∧
    D.instructions[i + 1]? = some (.absorb (Replacement.promotionEquation d l J.m J.k p.sign)) ∧
    D.instructions[i + 2]? = some (.solve b₀ (0 : Space 1) (fun _ => Fin.last (d + 1))) := by
  have length := C.boundary_succ hc
  change C.boundary (t + 1) = C.boundary t + 3 at length
  have get (i : ℕ) (hi : i < 3) : D.instructions[C.boundary t + i]? =
      (Change.promotion d b₀ p v).instructions[i]? := by
    rw [C.instruction_inside hc (Nat.le_add_right _ _) (by omega), Nat.add_sub_cancel_left]
  exact ⟨get 0 (by decide), get 1 (by decide), get 2 (by decide)⟩

theorem Segment.promotion_first (hc : C.changes[t]? = some (.promotion d b₀ p v)) :
    ∃ q ∈ C.interval (C.structuralIndex t),
      q.before = C.stage t ∧ q.instruction = .absorb (p.width.corrected v).formula := by
  have length := C.boundary_succ hc
  change C.boundary (t + 1) = C.boundary t + 3 at length
  obtain ⟨q, one, step, eq, _⟩ := Endpoint.positions_one (Segment.promotion_indices hc).1
  have inside : q ∈ C.inside t := by
    refine List.mem_iff_getElem?.mpr ⟨0, ?_⟩
    have old := (D.positions_get (C.boundary t) (by decide : 0 < 1)).symm
    rw [one, Nat.add_zero] at old
    rw [Segment.inside, List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero]
    exact old
  exact ⟨q, C.inside_interval (List.getElem?_eq_some_iff.mp hc).choose inside, eq, step⟩

theorem Endpoint.base_after_store {i : Instruction} (read : D.instructions[a]? = some i)
    (write : i.writesSlot = some d) :
    (D.atStep a).n = (D.atStep (a + 1)).n ∧ HEq (D.atStep a).b (D.atStep (a + 1)).b := by
  obtain ⟨_, _, f, rfl, _⟩ := D.each_write _ _ read d write
  obtain ⟨_, _, _, _, next⟩ := D.each_store _ _ read f rfl
  rw [← next]
  exact ⟨rfl, HEq.rfl⟩

theorem Segment.promotion_origin (hc : C.changes[t]? = some (.promotion d b₀ p v)) :
    (C.stage t).n = l + 1 ∧ HEq (C.stage t).b (Fin.append b₀ (0 : Space 1)) := by
  obtain ⟨first, eq, last⟩ := Segment.promotion_indices hc
  obtain ⟨m₁, b₁⟩ := Endpoint.base_after_store first (d := d) rfl
  obtain ⟨m₂, b₂⟩ := Endpoint.base_after_store eq (d := d + 1) rfl
  obtain ⟨_, _, _, _, _, _, H, _, _, _, _, _, before, _⟩ :=
    D.each_solve _ _ last l 1 (d + 1) b₀ 0 (fun _ => Fin.last (d + 1)) rfl
  have len := m₁.trans m₂
  have base := b₁.trans b₂
  rw [before] at len base
  exact ⟨len, base⟩

#print axioms Segment.promotion_indices
#print axioms Segment.promotion_first
#print axioms Endpoint.base_after_store
#print axioms Segment.promotion_origin

end Hilbert16.CleanRoom
