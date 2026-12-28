import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.InsertLogarithm.LogRelations
/-!
# Inserting one free scale

A new free residual may be inserted at any ordered cut. Old dependent
coefficient rows acquire a zero column, and old analytic backgrounds are
pulled back through the projection forgetting the new scale.
-/

noncomputable section

namespace Hilbert16.PackageProofs.InsertLogarithm

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- The new node and all embedded old free nodes. -/
def insertedFreeSet {m k : ℕ} (F : FlagSignature m k) (p : Fin (m + 1)) :
    Finset (Fin (m + 1)) := by
  classical
  exact insert p ((Finset.univ.filter (fun i => i ∈ Set.range F.freeNode)).image p.succAbove)

@[simp] theorem insertedFreeSet_new {m k : ℕ} (F : FlagSignature m k) (p : Fin (m + 1)) :
    p ∈ insertedFreeSet F p := by
  classical
  simp [insertedFreeSet]

@[simp] theorem insertedFreeSet_old {m k : ℕ} (F : FlagSignature m k) (p : Fin (m + 1))
    (i : Fin m) : p.succAbove i ∈ insertedFreeSet F p ↔ i ∈ Set.range F.freeNode := by
  classical
  simp [insertedFreeSet, Fin.succAbove_ne, Fin.succAbove_right_inj]

/-- Lift the old matrix, adjoining a zero row and a zero column. -/
def insertedCoefficient {m k : ℕ} (F : FlagSignature m k) (p : Fin (m + 1)) :
    Fin (m + 1) → Fin (m + 1) → ℝ :=
  Fin.insertNth (α := fun _ => Space (m + 1)) p 0
    (fun i => Fin.insertNth (α := fun _ => ℝ) p 0 (F.coefficient i))

/-- The old flag signature with one additional independent free node. -/
def insertedSignature {m k : ℕ} (F : FlagSignature m k) (p : Fin (m + 1)) :
    FlagSignature (m + 1) (insertedFreeSet F p).card := by
  classical
  apply signatureOfFreeSet (insertedFreeSet F p) (insertedCoefficient F p)
  · intro i j hij
    cases i using Fin.succAboveCases p with
    | x => simp [insertedCoefficient]
    | p i =>
      cases j using Fin.succAboveCases p with
      | x => simp [insertedCoefficient]
      | p j =>
        simpa only [insertedCoefficient, Fin.insertNth_apply_succAbove] using
          F.triangular i j ((Fin.succAboveOrderEmb p).le_iff_le.mp hij)
  · intro i hi
    cases i using Fin.succAboveCases p with
    | x => exact (hi (insertedFreeSet_new F p)).elim
    | p i =>
      have hnot : i ∉ Set.range F.freeNode := fun h => hi ((insertedFreeSet_old F p i).mpr h)
      obtain ⟨j, hij, hj, hbefore⟩ := F.leading i hnot
      refine ⟨p.succAbove j, (Fin.strictMono_succAbove p) hij, ?_, ?_⟩
      · simpa only [insertedCoefficient, Fin.insertNth_apply_succAbove] using hj
      · intro l hl
        cases l using Fin.succAboveCases p with
        | x => simp [insertedCoefficient]
        | p l =>
          simpa only [insertedCoefficient, Fin.insertNth_apply_succAbove] using
            hbefore l ((Fin.succAboveOrderEmb p).lt_iff_lt.mp hl)

@[simp] theorem insertedSignature_coefficient {m k : ℕ} (F : FlagSignature m k)
    (p : Fin (m + 1)) : (insertedSignature F p).coefficient = insertedCoefficient F p := rfl

@[simp] theorem insertedSignature_free_new {m k : ℕ} (F : FlagSignature m k)
    (p : Fin (m + 1)) : p ∈ Set.range (insertedSignature F p).freeNode := by
  change p ∈ Set.range ((insertedFreeSet F p).orderEmbOfFin rfl)
  rw [Finset.range_orderEmbOfFin]
  exact insertedFreeSet_new F p

@[simp] theorem insertedSignature_free_old {m k : ℕ} (F : FlagSignature m k)
    (p : Fin (m + 1)) (i : Fin m) :
    p.succAbove i ∈ Set.range (insertedSignature F p).freeNode ↔ i ∈ Set.range F.freeNode := by
  change p.succAbove i ∈ Set.range ((insertedFreeSet F p).orderEmbOfFin rfl) ↔ _
  rw [Finset.range_orderEmbOfFin]
  exact insertedFreeSet_old F p i


end Hilbert16.PackageProofs.InsertLogarithm
