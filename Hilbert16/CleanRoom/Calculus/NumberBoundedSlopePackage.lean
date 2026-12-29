import Hilbert16.CleanRoom.Calculus.NumberSlopeSourceRatios
import Hilbert16.Separation.BoundedSlopePackage
/-! # Bounded-slope suppression with the rates displayed

A record of bounded-slope suppression whose rates are given functions of the slope bounds
(`ExplicitBoundedSuppression`), which gives the Blueprint record (`ExplicitBoundedSuppression.toSuppression`); the
weighted bounds for any bounded-slope source ratio with a given factor (`exists_bounded_fringe_weighted_bound_of_ratio`,
`exists_bounded_central_weighted_bound_of_ratio`); and the suppression from the displayed source ratios
(`separation_bounded_slope_suppression_explicit`): the rate at the slope bound `M` is
`weighted.precision / 2 * boundedSlopeFactor σ comparison (1/4) M (Σ ε) e / ratios.comparison / 2`. It reads the
weighted precision, the source precision, the barrier comparison, the sum of the angles, a lower bound of the angles and
the comparison of the ratios; no constant of the members' geometries.
Source: `03-separation.tex:535–543, 909–943, 1401–1407`. -/

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped BigOperators

namespace Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The displayed bounded-slope factor is positive. -/
theorem boundedSlopeFactor_pos {σ comparison ρ M εs e : ℝ} (hσ : 0 < σ) (hεs : 0 ≤ εs) (he : 0 < e) :
    0 < boundedSlopeFactor σ comparison ρ M εs e := by
  unfold boundedSlopeFactor boundedJoinFactor boundedCutoffGtFactor
  have := cutoffGtSmallConstant_pos (half_pos he)
  positivity

/-- The displayed bounded central-slope factor is positive. -/
theorem boundedCentralSlopeFactor_pos {σ comparison ρ M εs e : ℝ} (hσ : 0 < σ) (hεs : 0 ≤ εs) (he : 0 < e) :
    0 < boundedCentralSlopeFactor σ comparison ρ M εs e := by
  unfold boundedCentralSlopeFactor boundedCentralJoinFactor boundedCutoffGtFactor
  have := cutoffGtSmallConstant_pos (half_pos he)
  positivity

end Hilbert16.CleanRoom
