import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OpeningCarried
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.ReorderStep
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionAnchors
import Hilbert16.CleanRoom.SectionRoom
import Hilbert16.CleanRoom.Segment
/-! # The initial reorder and its reference indices

The lower input moves by one position, and the index map is the
composition of the two strictly increasing selections.
Source: `05-elimination.tex:233–245,254–269,345–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

/-- The reorder reads each lower input one place up. -/
theorem reorder_input_lower {n K : ℕ} (b : Space n) (u : Space 1) (x : Space ((n + 1) + K))
    (j : Fin n) :
    affinePacketInput K (Fin.append b u) (Fin.cons (u 0) b : Space (n + 1)) (rotateFirst n) x
      (Fin.castAdd K (Fin.castAdd 1 j)) = x (Fin.castAdd K j.succ) := by
  rw [affinePacketInput_ordinary]
  show (Fin.append b u - rotateFirst n (Fin.cons (u 0) b : Space (n + 1)) +
      rotateFirst n (fun i => x (Fin.castAdd K i))) (Fin.castAdd 1 j) = _
  rw [Pi.add_apply, Pi.sub_apply, Fin.append_left,
    show (Fin.castAdd 1 j : Fin (n + 1)) = Fin.castSucc j from rfl, rotateFirst_castSucc,
    rotateFirst_castSucc, Fin.cons_succ]
  simp only [sub_self, zero_add]

theorem transverseCenter_self {N : ℕ} (w : Fin N) (y : Space N) : transverseCenter w y w = 0 := by
  simp [transverseCenter]

theorem transverseCenter_ne {N : ℕ} {w i : Fin N} (y : Space N) (h : i ≠ w) :
    transverseCenter w y i = y i := by
  simp [transverseCenter, h]

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace LiftRequest

variable {X I Y J D : Endpoint source} {e r : ℕ} {C : Segment Y J D} {L : Layout C e r}
  (R : LiftRequest X I L)

theorem referenceIndex_strictMono : StrictMono R.referenceIndex := fun _ _ h =>
  (Endpoint.indexAt_strictMono R.augmented.2.2.2.1) ((Endpoint.indexAt_strictMono C.earlier) h)

#print axioms reorder_input_lower
#print axioms referenceIndex_strictMono

end LiftRequest
end Hilbert16.CleanRoom
