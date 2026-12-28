import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.MeasureTheory.Function.Jacobian
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Challenge
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.Statements
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Counting hyperbolic periodic orbits represented by a matching atlas

A represented orbit determines a connected component in its matching fiber.
The exceptional orbits and the orbits represented in each chart therefore
admit a bound by the exceptional count and the sum of component bounds.
-/

noncomputable section

open Set
open scoped BigOperators

namespace Hilbert16.Blueprint.Packages

theorem matching_count_proof {d : ℕ} (A : Hilbert16.Blueprint.MatchingAtlas d)
    (hcomponents : ∀ i, (A.system i).UniformComponentBound) :
    Hilbert16.Blueprint.HyperbolicSquareBound d := by
  classical
  change ∃ B : ℕ, ∀ V : Hilbert16.PolynomialVectorField,
    V.DegreeLE d →
      (Hilbert16.Blueprint.hyperbolicCyclesInSquare V).encard ≤ B
  let N : Fin A.count → ℕ := fun i => Classical.choose (hcomponents i)
  have hN (i : Fin A.count) (p : Hilbert16.Blueprint.Space (A.parameterDimension i)) :
      (Hilbert16.Blueprint.components ((A.system i).fiber p)).encard ≤ N i :=
    Classical.choose_spec (hcomponents i) p
  refine ⟨A.exceptionalBound + ∑ i, N i, ?_⟩
  intro V hV
  let cycles := Hilbert16.Blueprint.hyperbolicCyclesInSquare V
  let exceptional := cycles ∩ A.exceptional V
  let bucket : Fin A.count → Set (Set Hilbert16.Plane) := fun i =>
    {C | C ∈ cycles ∧ C ∉ A.exceptional V ∧ ∃ x, A.representation i V C x}
  have hcover : cycles ⊆ exceptional ∪ ⋃ i, bucket i := by
    intro C hC
    change Hilbert16.Blueprint.IsHyperbolicOrbit V C ∧ C ⊆ Hilbert16.Blueprint.square at hC
    by_cases hE : C ∈ A.exceptional V
    · exact Set.mem_union_left _ ⟨hC, hE⟩
    · right
      obtain ⟨i, x, hrep⟩ := A.complete V C hV hC.1 hC.2 hE
      exact Set.mem_iUnion.2 ⟨i, ⟨hC, hE, ⟨x, hrep⟩⟩⟩
  have hexceptional : exceptional.encard ≤ A.exceptionalBound := by
    exact (Set.encard_mono Set.inter_subset_right).trans
      (A.exceptional_bound V hV)
  have hbucket (i : Fin A.count) :
      (bucket i).encard ≤
        (Hilbert16.Blueprint.components
          ((A.system i).fiber (A.parameter i V))).encard := by
    let fiber := (A.system i).fiber (A.parameter i V)
    let f : Set Hilbert16.Plane → Set (Hilbert16.Blueprint.Space (A.unknownDimension i)) :=
      fun C => if hC : C ∈ bucket i then
        connectedComponentIn fiber (Classical.choose hC.2.2)
      else ∅
    apply Set.encard_le_encard_of_injOn (f := f)
    · intro C hC
      dsimp [f]
      rw [dite_eq_left hC]
      refine ⟨Classical.choose hC.2.2,
        A.representation_zero i V C (Classical.choose hC.2.2)
          (Classical.choose_spec hC.2.2), rfl⟩
    · intro C hC D hD hEq
      dsimp [f] at hEq
      rw [dite_eq_left hC, dite_eq_left hD] at hEq
      have hCdata := Classical.choose_spec hC.2.2
      have hDdata := Classical.choose_spec hD.2.2
      exact A.component_injection i V C D
        (Classical.choose hC.2.2) (Classical.choose hD.2.2) hV
        hC.1.1 hD.1.1 hCdata hDdata hEq
  have hsum : (∑ i : Fin A.count, (bucket i).encard) ≤ ∑ i, (N i : ℕ∞) := by
    apply Finset.sum_le_sum
    intro i hi
    exact (hbucket i).trans (hN i (A.parameter i V))
  have hcount : cycles.encard ≤
      (A.exceptionalBound : ℕ∞) + ∑ i : Fin A.count, (N i : ℕ∞) := by
    calc
      cycles.encard ≤ (exceptional ∪ ⋃ i, bucket i).encard := Set.encard_mono hcover
      _ ≤ exceptional.encard + (⋃ i, bucket i).encard := Set.encard_union_le _ _
      _ ≤ exceptional.encard + ∑ i : Fin A.count, (bucket i).encard :=
        add_le_add_right (Set.encard_iUnion_le_of_fintype bucket) _
      _ ≤ A.exceptionalBound + ∑ i : Fin A.count, (N i : ℕ∞) :=
        add_le_add hexceptional hsum
  simpa [Nat.cast_add, Nat.cast_sum] using hcount

end Hilbert16.Blueprint.Packages

#print axioms Hilbert16.Blueprint.Packages.matching_count_proof
