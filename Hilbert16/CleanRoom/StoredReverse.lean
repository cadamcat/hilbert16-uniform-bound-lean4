import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The finite list of reverse stores read from the initial chart

The same stored Taylor polynomial is available at every later
position, with its derivatives computed on the independent inputs
of the original ambient chart. The center exponent is read at the
corresponding flag positions.
Source: `05-elimination.tex:233–245,254–281,283–317`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r depth cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {γ : Fin cnt → Space J.m}

def storedReverse (_R : LiftRequest X I L) (h : I.Earlier E)
    (depth : ℕ) (γ : Fin cnt → Space J.m) : Prop :=
  ∃ (same : J.m = I.m) (w : Fin I.n), w.val = J.n ∧
    h.ReverseList w depth (fun i j => γ i (Fin.cast same.symm j))

theorem storedReverse.extend (test : R.storedReverse h depth γ) (tail : E.Earlier Z) :
    R.storedReverse (h.trans tail) depth γ := by
  obtain ⟨same, w, hw, stored⟩ := test
  exact ⟨same, w, hw, stored.extend tail⟩

#print axioms storedReverse.extend

end Hilbert16.CleanRoom.LiftRequest
