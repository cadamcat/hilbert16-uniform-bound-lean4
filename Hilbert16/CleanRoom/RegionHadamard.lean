import Hilbert16.CleanRoom.RegionCompose
/-! # One growing family evaluated at two close argument maps -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric MeasureTheory
open scoped Topology Interval Nat ContDiff
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N M : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space N)}
  {a' : ℕ → Space M} {power' : ℕ} {slice' : ℕ → Set (Space M)}

/-- The points where a function is smooth to a finite order form an open set. -/
theorem isOpen_contDiffAt (g : Space M → ℝ) (n : ℕ) :
    IsOpen {p | ContDiffAt ℝ n g p} :=
  isOpen_iff_mem_nhds.2 fun p hp =>
    (show ContDiffAt ℝ n g p from hp).eventually (natCast_ne_infty n)

namespace NearIn

end NearIn

end Hilbert16.CleanRoom
