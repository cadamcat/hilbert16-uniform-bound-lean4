import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalModels.CompactOperationCoverStatement
import Hilbert16.TerminalModels.ConstantStateIdentities
noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set

/-- A compact set admits a finite cover by the smaller balls of analytic
operations that extend the same function. -/
theorem compact_analytic_operation_cover_proof : compactAnalyticOperationCoverClaim := by
  classical
  intro n K f hK hAnalytic
  let localOp : {x // x ∈ K} → BoundedAnalyticOperation n := fun x =>
    Classical.choose (analytic_germ_terminal_expression f x.1 (hAnalytic x.1 x.2))
  have localOp_spec (x : {x // x ∈ K}) :=
    Classical.choose_spec (analytic_germ_terminal_expression f x.1 (hAnalytic x.1 x.2))
  let U : {x // x ∈ K} → Set (Space n) := fun x =>
    Metric.ball x.1 (localOp x).radius
  have hU_open : ∀ x, IsOpen (U x) := fun _ => Metric.isOpen_ball
  have hU_cover : K ⊆ ⋃ x, U x := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    exact Metric.mem_ball_self (localOp ⟨x, hx⟩).radius_positive
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU_open hU_cover
  let op : Fin t.card → BoundedAnalyticOperation n := fun j =>
    localOp (t.equivFin.symm j).1
  refine ⟨t.card, op, ?_, ?_⟩
  · intro j
    exact (localOp_spec (t.equivFin.symm j).1).2.1
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht hx)
    obtain ⟨hit, hxi⟩ := Set.mem_iUnion.mp hi
    have hcenter := (localOp_spec i).1
    have hball : x ∈ Metric.ball (localOp i).center (localOp i).radius := by
      change x ∈ Metric.ball i.1 (localOp i).radius at hxi
      rw [hcenter]
      exact hxi
    refine ⟨t.equivFin ⟨i, hit⟩, ?_⟩
    simpa [op] using hball

#print axioms compact_analytic_operation_cover_proof

end Hilbert16.TerminalModels
