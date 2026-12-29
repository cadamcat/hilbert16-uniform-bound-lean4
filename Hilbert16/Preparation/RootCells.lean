import Hilbert16.Preparation.Cells
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Preparation.RealPreparation
import Hilbert16.Preparation.DefinableCoordinates
/-!
# Analytic root cells over an analytic base cell

Simple interior roots in a compact scalar window define finitely many
ordered analytic graph cells over a given analytic base cell, provided
the base and its root relation are definable.
-/

namespace Hilbert16.Preparation

open Filter Set
open scoped Topology

/-- Every analytic cylindrical cell is nonempty. -/
theorem IsAnalyticCell.nonempty {n : ℕ} {C : Set (Space n)}
    (hC : IsAnalyticCell C) : C.Nonempty := by
  induction hC with
  | point => exact ⟨0, mem_univ _⟩
  | @graph n B hB f hf ha ih =>
      obtain ⟨x, hx⟩ := ih
      exact ⟨Fin.snoc x (f x), by simpa using And.intro hx (rfl : f x = f x)⟩
  | @band n B hB f g hf hg haf hag hlt ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨t, hlo, hhi⟩ := exists_between (hlt x hx)
      exact ⟨Fin.snoc x t, by simpa using And.intro hx (And.intro hlo hhi)⟩
  | @upperRegion n B hB f hf ha ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨t, ht⟩ := exists_gt (f x)
      exact ⟨Fin.snoc x t, by simpa using And.intro hx ht⟩
  | @lowerRegion n B hB f hf ha ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨t, ht⟩ := exists_lt (f x)
      exact ⟨Fin.snoc x t, by simpa using And.intro hx ht⟩
  | @cylinder n B hB ih =>
      obtain ⟨x, hx⟩ := ih
      exact ⟨Fin.snoc x 0, by simpa using hx⟩

end Hilbert16.Preparation
