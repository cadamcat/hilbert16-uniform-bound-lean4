import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.PassiveResidualLayout
import Hilbert16.CleanRoom.Tools.PassiveResidualPermutation
/-! # The independent square with one passive residual -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E J D : Endpoint source}
  {C : Segment X I E} {V : Segment X J D}
  {L : Layout C 0 r} {M : Layout V 1 r} {q : Retention E D} {v : Fin (D.n + D.k)}
  {fresh : v ∉ range q.position} {size : D.n + D.k = E.n + E.k + 1}

/-- Pulling a point assembled on the retested layout back to the
earlier independent inputs forgets exactly the new parameter. -/
theorem addPassive_assemble (perm : M.perm = L.addPassivePermutation q v fresh size)
    {a t : ℕ} (clock : V.index a = C.index t) (z : Space (X.n + 1)) :
    q.project (M.assemble a z) = L.assemble t (fun j => z (Fin.castAdd 1 j)) := by
  funext j
  obtain ⟨j, rfl⟩ := L.perm.surjective j
  rw [q.project_eq, coordinateSelector_apply]
  induction j using Fin.addCases with
  | left j =>
    rw [← L.addPassivePermutation_ordinary q v fresh size j, ← perm]
    simp only [assemble, Equiv.symm_apply_apply, Fin.append_left]
  | right j =>
    simp only [Nat.add_zero]
    rw [← L.addPassivePermutation_free q v fresh size j, ← perm]
    simp only [assemble, Equiv.symm_apply_apply, Fin.append_right, clock]
    exact (Fin.append_right (fun j : Fin X.n => z (Fin.castAdd 1 j))
      (X.field.freeInput (X.anchors.point (C.index t))) j).symm

/-- On the common retested domain the exact square map consists of
the earlier physical map and the unchanged residual coordinate.
Source: `05-elimination.tex:84–98,233–249,818–845`. -/
theorem addPassive_square (perm : M.perm = L.addPassivePermutation q v fresh size)
    (compare : ∀ x ∈ D.field.core.realDomain, V.input x = C.input (q.project x))
    {a t : ℕ} (clock : V.index a = C.index t) (z : Space (X.n + 1)) (inside : z ∈ M.domain a) :
    M.square a z =
      Fin.append (L.physical t (fun j => z (Fin.castAdd 1 j))) (unknownBlock z) := by
  rw [square, physical, compare _ inside, addPassive_assemble perm clock]
  rfl

#print axioms addPassive_assemble
#print axioms addPassive_square

end Hilbert16.CleanRoom.Layout
