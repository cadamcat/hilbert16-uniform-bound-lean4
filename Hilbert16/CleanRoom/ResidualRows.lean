import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Admissibility
/-! # The triangular differential along a bounded residual

Only a used row can appear when differentiating the exponent.
Among those rows only the last node of the conversion chain can
have an explicit background derivative. By descending induction
the rows outside the chain have zero scale derivative.
Source: `02-flags.tex:159–188`, `05-elimination.tex:138–175,352–381`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k l n N : ℕ} {F : FlagSignature m k} {p : Promotion l m k}
  {node : Fin n ↪o Fin m} {a : ℕ → Space N} {U : Set (Space N)} {ξ : Fin N}
  {b : Fin m → Space N → ℝ} {ν z g d : Space m}

theorem Factors.used.next {i j : Fin m} (used : Factors.used F ν i)
    (edge : F.coefficient i j ≠ 0) (dep : j ∉ range F.freeNode) : Factors.used F ν j := by
  obtain ⟨hi, t, ht, path⟩ := used
  exact ⟨dep, t, ht, path.tail ⟨hi, edge⟩⟩

end Hilbert16.CleanRoom
