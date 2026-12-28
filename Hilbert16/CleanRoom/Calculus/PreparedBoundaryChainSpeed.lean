import Hilbert16.CleanRoom.Calculus.PreparedFreeBoundaryRelative
import Hilbert16.CleanRoom.Calculus.PreparedFreeTowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedLeadingLower
/-! # The real relative gap across a leading chain -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

/-- Upper and lower leading estimates on the actual dependent chain
bound the relative speed of the free boundary by its next dependent
speed. The terminal free rate is paid by a fixed polylogarithmic bound.
Source: `02-flags.tex:409–424,449–467`. -/
theorem freeBoundary_rateBounds_of_leadingChain {a C K : ℝ}
    (ha : 0 < a) (Cnonneg : 0 ≤ C) (hK : 0 < K) (N : ℕ) :
    ∃ floor : ℝ, ∀ u v x : ℝ, floor ≤ u → 1 ≤ v → 0 ≤ x →
      v ≤ K * u * (1 + Real.log u) ^ N →
      ∀ (d : ℕ) (f s : ℕ → ℝ),
        (∀ j ≤ d, max 1 (2 * Real.log (8 / a)) ≤ f j ∧ 1 ≤ s j) →
        (a * Real.exp u ≤ f 0 ∧ f 0 ≤ C * Real.exp u) →
        (a * (Real.exp u * v) ≤ s 0 ∧ s 0 ≤ C * Real.exp u * v) →
        (∀ j < d, (a * Real.exp (f j) ≤ f (j + 1) ∧ f (j + 1) ≤ C * Real.exp (f j)) ∧
          (a * (Real.exp (f j) * s j) ≤ s (j + 1) ∧ s (j + 1) ≤ C * Real.exp (f j) * s j)) →
        let Y := (Real.exp^[d]) (Real.exp u ^ 2)
        let W := freeBoundaryTowerDerivative (Real.exp u) v d
        (2 * Y * W + x - s d) / (Y ^ 2 + x - f d) ≤ 4 * s d ∧
          2 * Y * W ≤ 2 * Real.exp (f d / 2) := by
  obtain ⟨floor₀, base⟩ := freeBoundaryTower_base_from_polylog ha hK N
  let floor := max floor₀ (max 1 (Real.log (1 + 4 * C)))
  refine ⟨floor, ?_⟩
  intro u v x late vOne offset vBound d f s ready first firstSpeed step Y W
  have uOne : 1 ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans late)
  have link (j : ℕ) (hj : j < d) :
      8 * Real.exp (f j / 4) ≤ f (j + 1) ∧ Real.exp (f j / 4) ≤ s (j + 1) := by
    obtain ⟨logFloor, speedOne⟩ := ready j hj.le
    obtain ⟨value, rate⟩ := step j hj
    exact leadingRow_pays_boundary_step ha logFloor speedOne value.1 rate.1
  obtain ⟨yBase, wBase, firstRate⟩ := base u v (f 0) (s 0)
    ((le_max_left _ _).trans late) (zero_le_one.trans vOne) vBound first.1 firstSpeed.1
  have tower := freeBoundaryTower_bounds_of_lowerChain d f s yBase wBase firstRate link
  have polyLarge : 4 * C ≤ Real.exp u := by
    have cutoff := (le_max_right 1 _).trans ((le_max_right _ _).trans late)
    have large := Real.exp_le_exp.mpr cutoff
    rw [Real.exp_log (show 0 < 1 + 4 * C by positivity)] at large
    linarith only [large]
  have zOne : 1 ≤ Real.exp u := Real.one_le_exp (zero_le_one.trans uOne)
  obtain ⟨valueBound, _, lower, _⟩ := freeBoundaryTower_dominates_chain Cnonneg polyLarge zOne vOne
    d f s first.2 firstSpeed.2 (fun j hj => zero_le_one.trans (ready j hj).2)
    (fun j hj => ⟨(step j hj).1.2, (step j hj).2.2⟩)
  have yOne : 1 ≤ Y := (one_le_pow₀ zOne).trans lower
  have formal : Y * W ≤ Real.exp (f d / 4) * Real.exp (f d / 4) :=
    (mul_le_mul_of_nonneg_left tower.2.1 (zero_le_one.trans yOne)).trans
      (mul_le_mul_of_nonneg_right tower.1 (Real.exp_pos _).le)
  refine ⟨freeBoundary_relative_gap_speed yOne offset valueBound (ready d le_rfl).2 tower.2.2, ?_⟩
  rw [← Real.exp_add, show f d / 4 + f d / 4 = f d / 2 by ring] at formal
  linarith only [formal]

/-- The tower's logarithmic speed pays the relative boundary comparison.
Source: `02-flags.tex:327–336,449–467`. -/
theorem freeBoundary_relativeSpeed_of_leadingChain {a C K : ℝ}
    (ha : 0 < a) (Cnonneg : 0 ≤ C) (hK : 0 < K) (N : ℕ) :
    ∃ floor : ℝ, ∀ u v x : ℝ, floor ≤ u → 1 ≤ v → 0 ≤ x →
      v ≤ K * u * (1 + Real.log u) ^ N →
      ∀ (d : ℕ) (f s : ℕ → ℝ),
        (∀ j ≤ d, max 1 (2 * Real.log (8 / a)) ≤ f j ∧ 1 ≤ s j) →
        (a * Real.exp u ≤ f 0 ∧ f 0 ≤ C * Real.exp u) →
        (a * (Real.exp u * v) ≤ s 0 ∧ s 0 ≤ C * Real.exp u * v) →
        (∀ j < d, (a * Real.exp (f j) ≤ f (j + 1) ∧ f (j + 1) ≤ C * Real.exp (f j)) ∧
          (a * (Real.exp (f j) * s j) ≤ s (j + 1) ∧ s (j + 1) ≤ C * Real.exp (f j) * s j)) →
        let Y := (Real.exp^[d]) (Real.exp u ^ 2)
        let W := freeBoundaryTowerDerivative (Real.exp u) v d
        (2 * Y * W + x - s d) / (Y ^ 2 + x - f d) ≤ 4 * s d := by
  obtain ⟨floor, serve⟩ := freeBoundary_rateBounds_of_leadingChain ha Cnonneg hK N
  refine ⟨floor, fun u v x late vOne offset vBound d f s ready first firstSpeed step => ?_⟩
  exact (serve u v x late vOne offset vBound d f s ready first firstSpeed step).1

#print axioms freeBoundary_rateBounds_of_leadingChain
#print axioms freeBoundary_relativeSpeed_of_leadingChain

end Hilbert16.CleanRoom
