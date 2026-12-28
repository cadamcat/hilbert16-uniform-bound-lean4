import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.FiberFrontiers
/-! # Definable interiors in the physical fibers -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic)

def physicalFiberInterior {a : ℕ} (S : Set (Space (a + 2))) : Set (Space (a + 2)) :=
  (physicalFiberClosure Sᶜ)ᶜ

theorem globallySubanalytic_physicalFiberInterior {a : ℕ} {S : Set (Space (a + 2))}
    (hS : GloballySubanalytic S) : GloballySubanalytic (physicalFiberInterior S) :=
  (globallySubanalytic_physicalFiberClosure hS.compl).compl

theorem mem_physicalFiberInterior_iff {a : ℕ} (S : Set (Space (a + 2)))
    (p : Space a) (z : Plane) :
    Fin.append p (planeCoordinates z) ∈ physicalFiberInterior S ↔
      z ∈ interior {w : Plane | Fin.append p (planeCoordinates w) ∈ S} := by
  change (Fin.append p (planeCoordinates z) ∉ physicalFiberClosure Sᶜ) ↔ _
  rw [mem_physicalFiberClosure_iff]
  have heq : {w : Plane | Fin.append p (planeCoordinates w) ∈ Sᶜ} =
      {w : Plane | Fin.append p (planeCoordinates w) ∈ S}ᶜ := rfl
  rw [heq, closure_compl]
  simp

theorem physicalTuple_reconstruction {a : ℕ} (x : Space (a + 2)) :
    Fin.append (fun i => x (Fin.castAdd 2 i))
      (planeCoordinates (x (Fin.natAdd a 0), x (Fin.natAdd a 1))) = x := by
  have heq : planeCoordinates (x (Fin.natAdd a 0), x (Fin.natAdd a 1)) =
      fun i : Fin 2 => x (Fin.natAdd a i) := by
    funext i
    fin_cases i <;> simp [planeCoordinates]
  rw [heq]
  exact Fin.append_castAdd_natAdd

theorem physicalFiberInterior_subset {a : ℕ} (S : Set (Space (a + 2))) :
    physicalFiberInterior S ⊆ S := by
  intro x hx
  have h := (mem_physicalFiberInterior_iff S (fun i => x (Fin.castAdd 2 i))
    (x (Fin.natAdd a 0), x (Fin.natAdd a 1))).mp
      (by simpa only [physicalTuple_reconstruction] using hx)
  simpa only [mem_setOf_eq, physicalTuple_reconstruction] using interior_subset h

theorem physicalFiberInterior_fiber_open {a : ℕ} (S : Set (Space (a + 2)))
    (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ physicalFiberInterior S} := by
  simpa only [mem_physicalFiberInterior_iff, setOf_mem_eq] using
    (isOpen_interior : IsOpen (interior {z : Plane | Fin.append p (planeCoordinates z) ∈ S}))

#print axioms physicalFiberInterior_subset
#print axioms globallySubanalytic_physicalFiberInterior

end Hilbert16.ScalarSubdivision
