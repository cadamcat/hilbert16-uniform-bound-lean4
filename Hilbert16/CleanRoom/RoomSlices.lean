import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RegionRoom
/-! # Frozen slices through single steps

The points whose old free inputs are those of the anchor form a convex
set containing the anchor. Moves and regular solves keep every free
input, so they carry the frozen points of the new chart to the frozen
points of the old one. Source: `05-elimination.tex:96–98,495–506`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem frozenSlice_anchor {n k k₀ : ℕ} (free : Fin k₀ → Fin k) (a : ℕ → Space (n + k)) (i : ℕ) :
    a i ∈ frozenSlice free a i := fun _ => rfl

theorem frozenSlice_convex {n k k₀ : ℕ} (free : Fin k₀ → Fin k) (a : ℕ → Space (n + k)) (i : ℕ) :
    Convex ℝ (frozenSlice free a i) := by
  intro x hx y hy s t hs ht hst j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hx j, hy j, ← add_mul, hst, one_mul]

end Hilbert16.CleanRoom
