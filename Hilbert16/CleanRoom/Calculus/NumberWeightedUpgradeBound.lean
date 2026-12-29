import Hilbert16.CleanRoom.Calculus.NumberRateBounds
import Hilbert16.CleanRoom.Calculus.NumberZeroUpgradeBound
/-! # The upgrade from the weighted estimate at a precision fixed by numbers

The weighted estimate gives both slope regimes with displayed rates (`separation_bounded_slope_suppression_explicit`,
`separation_large_slope_central_explicit`), from source ratios with displayed factors (`ExplicitSourceRatios`); the
central suppression is taken at the precision of an upper bound `c₀` of the proxies' comparison, and the wide rectangle
turns them into a preceding-transition upgrade (`wide_rectangle_upgrade_displayed`). Its precision is at least
`weightedUpgradeRate m σ₀ e c₀ N acoef Sall ε₀`, a number of a lower bound `σ₀` of the source and weighted
precisions, a lower bound `e` of the angles, `c₀`, the speed number `N`, a lower bound `acoef` of the positive
coefficients, the sum `Sall` of the absolute coefficients and an upper bound `ε₀` of the sum of the angle bounds.
Source: `03-separation.tex:909–1058,1401–1407`. -/

open Set Hilbert16.Blueprint Hilbert16.Separation
open scoped BigOperators

namespace Hilbert16.CleanRoom

/-- The precision of the upgrade from the weighted estimate. -/
noncomputable def weightedUpgradeRate (m : ℕ) (σ e comparison N acoef Sall εs : ℝ) : ℝ :=
  upgradeRate m σ e (min (largeSlopeSourceFactor N comparison (1 / 4) acoef Sall) 1 / 2) 1
    (fun _ high => σ / 2 * boundedCentralSlopeFactor σ comparison (1 / 4) high εs e /
      sourceRatioComparison comparison / 2)
    (fun M => σ / 2 * boundedSlopeFactor σ comparison (1 / 4) M εs e / sourceRatioComparison comparison / 2)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

end Hilbert16.CleanRoom
