import Mathlib.Topology.Order.Compact
import Hilbert16.Preparation.Statements
/-!
# Real bounds for analytic strong units

The closed argument cube is compact. A positive analytic function on a
neighborhood of that cube has a positive minimum and a finite maximum.
-/

namespace Hilbert16.Preparation

open Set

/-- The closed argument cube is compact in every finite dimension. -/
theorem isCompact_argumentCube (n : ℕ) : IsCompact (argumentCube n) := by
  have hc : IsCompact {x : Space n | ∀ j, x j ∈ Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  simpa only [argumentCube, abs_le, mem_Icc] using hc

/-- A positive analytic strong unit has uniform real upper and positive lower bounds. -/
theorem strongUnit_bounds {n : ℕ} (U : Space n → ℝ)
    (hU : AnalyticOnNhd ℝ U (argumentCube n))
    (hpos : ∀ x ∈ argumentCube n, 0 < U x) :
    ∃ lower upper : ℝ, 0 < lower ∧
      ∀ x ∈ argumentCube n, lower ≤ U x ∧ U x ≤ upper := by
  have hne : (argumentCube n).Nonempty := ⟨0, fun _ => by simp⟩
  obtain ⟨lo, hlo, hmin⟩ := (isCompact_argumentCube n).exists_isMinOn hne hU.continuousOn
  obtain ⟨hi, hhi, hmax⟩ := (isCompact_argumentCube n).exists_isMaxOn hne hU.continuousOn
  refine ⟨U lo, U hi, hpos lo hlo, ?_⟩
  intro x hx
  exact ⟨hmin hx, hmax hx⟩

/-- Every unit in a prepared family has bounds on its full closed argument cube. -/
theorem PreparedFamily.unit_bounds {n N : ℕ} {C : Set (Space (n + 1))}
    {f : Fin N → Space (n + 1) → ℝ} (P : PreparedFamily C f) (i : Fin N) :
    ∃ lower upper : ℝ, 0 < lower ∧ ∀ x ∈ argumentCube P.argumentCount,
      lower ≤ P.unit i x ∧ P.unit i x ≤ upper := by
  obtain ⟨W, _, hsub, hunit⟩ := P.unitNeighborhood
  exact strongUnit_bounds (P.unit i)
    (fun x hx => (hunit i).1 x (hsub hx))
    (fun x hx => (hunit i).2 x (hsub hx))

end Hilbert16.Preparation
