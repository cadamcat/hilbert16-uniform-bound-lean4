import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.SectionRoom
import Hilbert16.CleanRoom.Tools.RegularContinuationReceipt
/-! # Power neighborhoods after changing the reference multiplier

A square of the new realized width eventually lies below the
numerical reference width. Doubling a fixed room exponent retains
the entire power ball on that same reference sequence.
Source: `05-elimination.tex:593–605,636–649,875–899`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N : ℕ} {a : ℕ → Space N} {ρ σ : ℕ → ℝ} {pw : ℕ}
  {slice : ℕ → Set (Space N)} {U : Set (Space N)}

/-- The same ball constant works with twice the exponent. -/
theorem RoomIn.of_square_le (room : RoomIn a ρ pw slice U)
    (cmp : ∀ᶠ i in atTop, σ i ^ 2 ≤ ρ i) : RoomIn a σ (2*pw) slice U := by
  obtain ⟨c,hc,inside⟩ := room
  refine ⟨c,hc,?_⟩
  filter_upwards [inside,cmp] with i admitted h x hx
  apply admitted
  refine ⟨?_,hx.2⟩
  apply ball_subset_ball _ hx.1
  rw [pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h _) hc.le

#print axioms RoomIn.of_square_le

end Hilbert16.CleanRoom
