import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExecutedStore
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectionPosition
import Hilbert16.CleanRoom.ShiftStore
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.WrittenSlot
/-! # The prescribed width on the independent chart of the first solve

Before the transverse change the finite Taylor list only adds
slots. The intervening selection changes the clock, while the
formula of the width reads the same slots as on the initial chart.
Source: `05-elimination.tex:233–245,254–281,408–423`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k j : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {V : Segment X I E} {w : StageWidth I}

theorem shift_at_store (calculus : Packages.FormulaPacketClosure source)
    (prev : I.shiftedWidth (V.stage j) w j)
    {d l : ℕ} {f : PacketFormula d l I.m I.k}
    (read : V.changes[j]? = some (.store f)) :
    I.shiftedWidth (V.stage (j + 1)) w (j + 1) := by
  have length := V.boundary_succ read
  change V.boundary (j + 1) = V.boundary j + 1 at length
  have entry := V.instruction_inside read le_rfl (by omega : V.boundary j < V.boundary (j + 1))
  rw [Nat.sub_self] at entry
  change E.instructions[V.boundary j]? = some (.absorb f) at entry
  obtain ⟨_, _, g, eq, _⟩ := E.each_write _ _ entry d rfl
  obtain ⟨adm, ok, pos, can, next⟩ := E.each_store _ _ entry g eq
  rw [stage, length, ← next]
  exact prev.store calculus g adm ok pos can

theorem shift_at_selection (calculus : Packages.FormulaPacketClosure source)
    (prev : I.shiftedWidth (V.stage j) w j)
    (read : V.changes[j]? = some .select) :
    I.shiftedWidth (V.stage (j + 1)) w j := by
  have length := V.boundary_succ read
  change V.boundary (j + 1) = V.boundary j + 1 at length
  have entry := V.instruction_inside read le_rfl (by omega : V.boundary j < V.boundary (j + 1))
  rw [Nat.sub_self] at entry
  change E.instructions[V.boundary j]? = some .select at entry
  obtain ⟨s, strict, next⟩ := E.each_selection _ _ entry rfl
  rw [stage, length, ← next]
  exact prev.select calculus s strict

theorem width_after_stores (calculus : Packages.FormulaPacketClosure source)
    (regular : w.Regular I)
    (stores : ∀ i < j, ∃ (d l : ℕ) (f : PacketFormula d l I.m I.k), V.changes[i]? = some (.store f)) :
    I.shiftedWidth (V.stage j) w j := by
  induction j with
  | zero =>
    rw [V.stage_zero]
    exact .start regular
  | succ j ih =>
    obtain ⟨_, _, _, read⟩ := stores j (Nat.lt_succ_self _)
    exact shift_at_store calculus (ih (fun i hi => stores i (by omega))) read

theorem width_at_opening (calculus : Packages.FormulaPacketClosure source)
    (regular : w.Regular I) {xs ys : List (Change I.m I.k)}
    (split : V.changes = xs ++ .select :: ys)
    (stores : ∀ c ∈ xs, ∃ (d l : ℕ) (f : PacketFormula d l I.m I.k), c = .store f) :
    I.shiftedWidth (V.stage (xs.length + 1)) w xs.length := by
  apply shift_at_selection calculus
  · apply width_after_stores calculus regular
    intro i hi
    obtain ⟨d, l, f, eq⟩ := stores _ (List.getElem_mem hi)
    exact ⟨d, l, f, by rw [split, List.getElem?_append_left hi, List.getElem?_eq_getElem hi, eq]⟩
  · rw [split, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl

#print axioms shift_at_store
#print axioms shift_at_selection
#print axioms width_at_opening

end Hilbert16.CleanRoom.Segment
