import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExecutedStore
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreshTypes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
/-! # The initial chart and last equation of a regular change

The first store records the count and dimensions of its
arguments. The origin of the final old variable is read
from the following interchange, and the final equation uses
the newly assigned last slot.
Source: `05-elimination.tex:254–269,310–332,710–724`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d m' n' k' d' : ℕ}

theorem Instruction.regular_slot {f : PacketFormula d n m k}
    {g : PacketFormula d' n' m' k'}
    (same : Instruction.absorb f = .absorb g) (l : ℕ) :
    d = d' ∧ Instruction.absorb (Replacement.regularEquation d l m k) =
      Instruction.absorb (Replacement.regularEquation d' l m' k') := by
  cases same
  exact ⟨rfl, rfl⟩

theorem Change.regular_shape {l : ℕ} (hm : m = m') (hk : k = k')
    (b : Space l) (z u : Space 1) (f : PacketFormula d (l + 1) m k) :
    ((Change.regular b z u f).cast hm hk).shape = some (.regular b z u) := by
  subst m' k'
  rfl

variable {T : Type} {a l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U D : Endpoint source}
  {b₀ : Space l} {z u : Space 1} {f : U.Expression}

theorem Endpoint.origin_before_store
    (start : D.atStep a = U) (read : D.instructions[a]? = some (.absorb f))
    (enter : D.instructions[a + 1]? = some (.passive u))
    (swap : D.instructions[a + 2]? = some (.affine (Fin.append (Fin.append b₀ z) u)
      (Fin.append (Fin.append b₀ u) z) (Replacement.swap l))) :
    U.n = l + 1 ∧ HEq U.b (Fin.append b₀ z) := by
  have item := D.each_store _ _ read
  rw [start] at item
  obtain ⟨adm, ok, pos, can, next⟩ := item _ rfl
  exact Endpoint.origin_at_fresh (U := (U.history.absorb f adm ok pos can).endpoint) next.symm enter swap

#print axioms Instruction.regular_slot
#print axioms Change.regular_shape
#print axioms Endpoint.origin_before_store

end Hilbert16.CleanRoom
