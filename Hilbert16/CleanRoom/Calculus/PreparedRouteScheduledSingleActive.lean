import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleBounds
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # Enumeration of the independent physical rows -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open ContinuousLinearMap

/-- Select the complement of the fixed free entries in a
physical product. Inserted free coordinates may themselves be
physical inputs in a later call.
Source: `05-elimination.tex:84–98,184–218,710–729`. -/
structure ScheduledActiveRows (E : ScheduledPreparedEndpoint source) (q : ℕ) where
  rows : Fin q ↪ Fin (E.n+E.k)
  fixed : ∀ i, Fin.natAdd E.n (E.oldFree i) ∉ range rows
  ordinary : ∀ i, Fin.castAdd E.k i ∈ range rows
  extra : ∀ i, i ∉ range E.oldFree → Fin.natAdd E.n i ∈ range rows

namespace ScheduledActiveRows

variable {q : ℕ} (X : ScheduledActiveRows E q)

theorem exists_rows (E : ScheduledPreparedEndpoint source) :
    ∃ q, Nonempty (ScheduledActiveRows E q) := by
  classical
  let I := {j : Fin (E.n+E.k) // ∀ i, j ≠ Fin.natAdd E.n (E.oldFree i)}
  let e := Fintype.equivFin I
  let f : Fin (Fintype.card I) ↪ Fin (E.n+E.k) :=
    e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have read (j : I) : f (e j) = j.val := congrArg Subtype.val (e.symm_apply_apply j)
  refine ⟨_, ⟨⟨f, ?_, ?_, ?_⟩⟩⟩
  · rintro i ⟨a, h⟩
    exact (e.symm a).property i h
  · intro j
    have ne : ∀ i, Fin.castAdd E.k j ≠ Fin.natAdd E.n (E.oldFree i) := by
      intro i h
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    exact ⟨_, read ⟨_, ne⟩⟩
  · intro j hj
    have ne : ∀ i, Fin.natAdd E.n j ≠ Fin.natAdd E.n (E.oldFree i) :=
      fun i eq => hj ⟨i, Fin.natAdd_injective _ _ eq.symm⟩
    exact ⟨_, read ⟨_, ne⟩⟩

open Classical in
def vary : Space q →L[ℝ] Space (E.n+E.k) :=
  ContinuousLinearMap.pi fun i => if h : i ∈ range X.rows then ContinuousLinearMap.proj h.choose else 0

theorem read (v : Space q) (i : Fin q) : X.vary v (X.rows i) = v i := by
  classical
  have h : X.rows i ∈ range X.rows := ⟨i, rfl⟩
  have eq := X.rows.injective h.choose_spec
  simp only [vary, ContinuousLinearMap.pi_apply, h, dite_true, eq]
  rfl

theorem off (v : Space q) (j : Fin (E.n+E.k)) (outside : j ∉ range X.rows) : X.vary v j = 0 := by
  classical
  simp only [vary, ContinuousLinearMap.pi_apply, outside, dite_false, zero_apply]

theorem frozen (v : Space q) (i : Fin k) : X.vary v (Fin.natAdd E.n (E.oldFree i)) = 0 :=
  X.off v _ (X.fixed i)

theorem unit : ‖X.vary‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun j => ?_
  by_cases kept : j ∈ range X.rows
  · obtain ⟨i, rfl⟩ := kept
    rw [X.read]
    exact norm_le_pi_norm _ _
  rw [X.off v _ kept, norm_zero]
  exact norm_nonneg _

theorem single (i : Fin q) : X.vary (Pi.single i 1) = Pi.single (X.rows i) 1 := by
  funext j
  by_cases kept : j ∈ range X.rows
  · obtain ⟨j, rfl⟩ := kept
    rw [X.read]
    simp only [Pi.single_apply, X.rows.injective.eq_iff]
  rw [X.off _ _ kept, Pi.single_eq_of_ne (show j ≠ X.rows i from fun eq => kept ⟨i, eq.symm⟩)]

def slice (z : Fin E.n) : ScheduledRatioGraph.Slice E z q where
  rows := X.rows
  vary := X.vary
  unit := X.unit
  reads := X.read
  axis := (X.ordinary z).choose
  last := (X.ordinary z).choose_spec
  column := by rw [X.single, (X.ordinary z).choose_spec]

#print axioms exists_rows
#print axioms read
#print axioms off
#print axioms frozen
#print axioms unit
#print axioms single
#print axioms slice

end ScheduledActiveRows

end Hilbert16.CleanRoom.Route
