import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledActiveSquare
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayExternal
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # Separating the exogenous input in the active square -/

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

/-- All inputs except the original frozen ones and one designated
parameter. The parameter may be ordinary or free.
Source: `05-elimination.tex:103–135,333–345,836–861`. -/
structure ScheduledParameterRows (E : ScheduledPreparedEndpoint source) (q : ℕ)
    (ξ : Fin (E.n+E.k)) where
  rows : Fin q ↪ Fin (E.n+E.k)
  fixed : ∀ i, Fin.natAdd E.n (E.oldFree i) ∉ range rows
  fresh : ξ ∉ range rows
  active : ∀ i, ξ ≠ Fin.natAdd E.n (E.oldFree i)
  cover : ∀ i, i ∉ range rows → i ≠ ξ → ∃ j, i = Fin.natAdd E.n (E.oldFree j)

namespace ScheduledParameterRows

variable {q : ℕ} {ξ : Fin (E.n+E.k)} (X : ScheduledParameterRows E q ξ)

include X in
theorem cardinal : q + 1 + k = E.n + E.k := by
  let f := Sum.elim (Sum.elim (⇑X.rows) (fun _ : Unit => ξ)) (fun i => Fin.natAdd E.n (E.oldFree i))
  have bij : Function.Bijective f := by
    constructor
    · rintro ((a|a)|a) ((b|b)|b) h
      · exact congrArg Sum.inl (congrArg Sum.inl (X.rows.injective h))
      · exact (X.fresh ⟨a, h⟩).elim
      · exact (X.fixed b ⟨a, h⟩).elim
      · exact (X.fresh ⟨b, h.symm⟩).elim
      · rfl
      · exact (X.active b h).elim
      · exact (X.fixed a ⟨b, h.symm⟩).elim
      · exact (X.active a h.symm).elim
      · exact congrArg Sum.inr (E.oldFree.injective (Fin.natAdd_injective _ _ h))
    · intro i
      by_cases kept : i ∈ range X.rows
      · obtain ⟨j, rfl⟩ := kept
        exact ⟨.inl (.inl j), rfl⟩
      by_cases eq : i = ξ
      · exact ⟨.inl (.inr ()), eq.symm⟩
      obtain ⟨j, read⟩ := X.cover i kept eq
      exact ⟨.inr j, read.symm⟩
  simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] using
    Fintype.card_congr (Equiv.ofBijective f bij)

theorem exists_rows (active : ∀ i, ξ ≠ Fin.natAdd E.n (E.oldFree i)) (size : q + 1 + k = E.n + E.k) :
    Nonempty (ScheduledParameterRows E q ξ) := by
  classical
  let I := {j : Fin (E.n+E.k) // j ≠ ξ ∧ ∀ i, j ≠ Fin.natAdd E.n (E.oldFree i)}
  let e := Fintype.equivFin I
  let f : Fin (Fintype.card I) ↪ Fin (E.n+E.k) :=
    e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have read (j : I) : f (e j) = j.val := congrArg Subtype.val (e.symm_apply_apply j)
  have draft : Nonempty (ScheduledParameterRows E (Fintype.card I) ξ) := by
    refine ⟨⟨f, ?_, ?_, active, ?_⟩⟩
    · rintro i ⟨a, h⟩
      exact (e.symm a).property.2 i h
    · rintro ⟨a, h⟩
      exact (e.symm a).property.1 h
    · intro i outside ne
      by_contra! deny
      exact outside ⟨_, read ⟨i, ne, deny⟩⟩
  obtain ⟨Y⟩ := draft
  have eq : q = Fintype.card I := by have := Y.cardinal; omega
  subst q
  exact ⟨Y⟩

open Classical in
def vary : Space q × ℝ →L[ℝ] Space (E.n+E.k) :=
  ContinuousLinearMap.pi fun i => if h : i ∈ range X.rows then
    (ContinuousLinearMap.proj h.choose : Space q →L[ℝ] ℝ) ∘L fst ℝ (Space q) ℝ
  else if i = ξ then snd ℝ (Space q) ℝ else 0

theorem read (v : Space q × ℝ) (i : Fin q) : X.vary v (X.rows i) = v.1 i := by
  classical
  have h : X.rows i ∈ range X.rows := ⟨i, rfl⟩
  have eq := X.rows.injective h.choose_spec
  simp only [vary, ContinuousLinearMap.pi_apply, h, dite_true, eq]
  rfl

theorem parameter (v : Space q × ℝ) : X.vary v ξ = v.2 := by
  classical
  simp only [vary, ContinuousLinearMap.pi_apply, X.fresh, dite_false, ite_true]
  rfl

theorem frozen (v : Space q × ℝ) : ScheduledFrozen E (X.vary v) := by
  classical
  intro i
  simp only [vary, ContinuousLinearMap.pi_apply, X.fixed, dite_false, (X.active i).symm, ite_false, zero_apply]

theorem restore {v : Space (E.n+E.k)} (frozen : ScheduledFrozen E v) :
    X.vary (v ∘ X.rows, v ξ) = v := by
  funext i
  by_cases used : i ∈ range X.rows
  · obtain ⟨j, rfl⟩ := used
    exact X.read _ _
  by_cases eq : i = ξ
  · rw [eq, X.parameter]
  obtain ⟨j, rfl⟩ := X.cover i used eq
  exact (X.frozen _ j).trans (frozen j).symm

theorem unit : ‖X.vary‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun j => ?_
  by_cases kept : j ∈ range X.rows
  · obtain ⟨i, rfl⟩ := kept
    rw [X.read]
    exact (norm_le_pi_norm v.1 i).trans (le_max_left _ _)
  by_cases eq : j = ξ
  · rw [eq, X.parameter]
    exact le_max_right _ _
  obtain ⟨i, rfl⟩ := X.cover j kept eq
  rw [X.frozen _ i, norm_zero]
  exact norm_nonneg _

end ScheduledParameterRows

#print axioms ScheduledParameterRows.cardinal
#print axioms ScheduledParameterRows.exists_rows
#print axioms ScheduledParameterRows.read
#print axioms ScheduledParameterRows.parameter
#print axioms ScheduledParameterRows.frozen
#print axioms ScheduledParameterRows.restore
#print axioms ScheduledParameterRows.unit

end Hilbert16.CleanRoom.Route
