import Hilbert16.FlagPaths.ConstructionLimits
import Hilbert16.FlagPaths.PathConstruction
import Hilbert16.FlagPaths.RealBlockEnd
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealFree
/-! # A common threshold for the exponential caps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cap

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}

/-- For a fixed early path, the input to the cap grows only
exponentially. The scale of the child grows at least doubly
exponentially. Source: `02-flags.tex:470–487`. -/
theorem ray {ε : ℝ} (pos : 0 < ε) (x a : ℝ) :
    ∀ᶠ u in atTop, ∀ y : ℝ, Real.exp u ≤ y → expGap x a u ≤ ε * Real.exp y := by
  filter_upwards [Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (x / Real.exp a / ε))] with u hu
  intro y hy
  have bound : x / Real.exp a ≤ ε * Real.exp u := by
    rw [mul_comm ε]
    exact (div_le_iff₀ pos).mp hu
  calc expGap x a u = (x / Real.exp a) * Real.exp u := by
        rw [expGap,Real.exp_sub]
        ring
    _ ≤ ε * Real.exp u * Real.exp u := mul_le_mul_of_nonneg_right bound (Real.exp_pos u).le
    _ = ε * Real.exp u ^ 2 := by ring
    _ ≤ ε * Real.exp (Real.exp u) := mul_le_mul_of_nonneg_left
          (sq_le_exp (Real.exp_pos u).le) pos.le
    _ ≤ ε * Real.exp y := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) pos.le

/-- Late members use the vanishing tuning bound, earlier
members use the finite maximum of their real thresholds.
No later choice of the working anchor is required.
Source: `02-flags.tex:305–322,470–487`. -/
theorem uniform {τ : ℕ → ℝ} (small : Tendsto τ atTop (𝓝 0)) (positive : ∀ q, 0 < τ q)
    (x a : ℕ → ℝ) (hx : ∀ q, 0 < x q) (f : ℕ → ℝ → ℝ)
    (lower : ∀ q u, Real.exp u ≤ f q u) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ u in atTop, ∀ q, capFun (x q) (a q) (τ q) (f q) u ≤ ε * Real.exp (f q u) := by
  obtain ⟨N,late⟩ := eventually_atTop.mp (small.eventually (gt_mem_nhds pos))
  have early := eventually_all.mpr fun i : Fin N => ray pos (x i.val) (a i.val)
  filter_upwards [early] with u bound
  intro q
  by_cases h : q < N
  · exact (capFun_le_left (hx q) (positive q) u).trans
      (bound ⟨q,h⟩ _ (lower q u))
  · exact (capFun_le_right (hx q) (positive q) u).trans
      (mul_le_mul_of_nonneg_right (late q (le_of_not_gt h)).le (Real.exp_pos _).le)

#print axioms ray
#print axioms uniform

end Hilbert16.CleanRoom.Cap
