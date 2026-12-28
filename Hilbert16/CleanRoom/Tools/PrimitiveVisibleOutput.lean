import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PrimitiveRowModels
/-! # Visible responses with their selected primitive rows -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

def VisibleOutputWithPrimitiveRows (X : Endpoint source) (i : Fin (X.d + 1)) : Prop :=
  Reached source fun I => Reached source fun E =>
    ∃ (C : Segment X I E) (r : ℕ) (L : Layout C 0 r) (ok : L.Regular),
      E.UnitAt (C.outputSlot i ok.1.slots) ∧
      (∀ order : ℕ, ∃ D : PrefixData I, L.Controlled D
        (fun a => min 1 |X.samples i (C.clock a)|) order none) ∧ C.retention.PrimitiveRowModels

theorem VisibleOutputWithPrimitiveRows.visible {X : Endpoint source} {i : Fin (X.d + 1)}
    (response : VisibleOutputWithPrimitiveRows X i) : VisibleOutput X i := by
  apply Reached.elim response
  intro I reached
  apply I.reached
  apply Reached.elim reached
  rintro E ⟨C, r, L, ok, unit, controls, _⟩
  exact E.reached _ ⟨C, r, L, ok, unit, controls⟩

#print axioms VisibleOutputWithPrimitiveRows.visible

end Hilbert16.CleanRoom
