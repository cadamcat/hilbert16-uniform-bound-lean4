import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.PowerChargeFormation
import Hilbert16.PowerAnnuli.PowerSlowFormation
/-!
# Combinatorial core of additive/rate specs from profile families

Rates `dᵢ` are profile state powers and `pᵢ` clock powers. Vanishing rates
form the slow list; nonvanishing rates split by the sign of `dᵢ·κ` into
adverse/favorable charge lists in the common lattice unit, with the powers
pulled back to each side. This bundle is the combinatorial input to the
frozen library chains (`PowerLibraryChain`). The trivial spec below carries
the zero field on the full space: it satisfies every field-side requirement
(`larger_room`, `zero_fast`), scoping the remaining spec work to the
certificate's field-identity match at letter assembly.
Source design: `06-additive.tex:65–76`, `10-terminal.tex:488–513`.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint

variable {n : ℕ}

/-- Slow list plus adverse/favorable charge lists, powers and the common unit. -/
structure AdditiveRateSplit where
  slow : SlowProfileList
  left : ChargeList
  right : ChargeList
  leftPower : Fin left.count → ℚ
  rightPower : Fin right.count → ℚ
  denominator : ℕ
  denom_pos : 0 < denominator

/-- The rate split of an abstract rate/power pair at sign `κ`. -/
def additiveRateSplit (d p : Fin n → ℚ) (κ : ℝ)
    (h : ∀ j, d j = 0 → p j ≠ 0) : AdditiveRateSplit where
  slow := slowListOfVanishing d p h
  left := chargeListOfFinset d (adverseIndexSet d κ) (adverseIndexSet_nonzero d κ)
  right := chargeListOfFinset d (favorableIndexSet d κ)
    (favorableIndexSet_nonzero d κ)
  leftPower := chargePowerOf p (adverseIndexSet d κ)
  rightPower := chargePowerOf p (favorableIndexSet d κ)
  denominator := chargeDenominator d
  denom_pos := chargeDenominator_pos d

/-- Every slow exponent is a power at a vanishing-rate index. -/
theorem additiveRateSplit_slow_mem (d p : Fin n → ℚ) (κ : ℝ)
    (h : ∀ j, d j = 0 → p j ≠ 0)
    (k : Fin (additiveRateSplit d p κ h).slow.count) :
    ∃ j, d j = 0 ∧
      (additiveRateSplit d p κ h).slow.exponent k = p j := by
  have hmem := slowListOfVanishing_mem d p h
    (k.cast (by simp only [additiveRateSplit]))
  obtain ⟨j, hj0, hjp⟩ := hmem
  exact ⟨j, hj0, hjp⟩

/-- Each left charge recovers `|d|` in the common unit. -/
theorem additiveRateSplit_left_spec (d p : Fin n → ℚ) (κ : ℝ)
    (h : ∀ j, d j = 0 → p j ≠ 0)
    (k : Fin (additiveRateSplit d p κ h).left.count) :
    (((additiveRateSplit d p κ h).left.weight k : ℕ) : ℚ) =
      ((additiveRateSplit d p κ h).denominator : ℚ) *
        |d ((adverseIndexSet d κ).orderEmbOfFin rfl k)| := by
  have hspec := chargeListOfFinset_spec d (adverseIndexSet d κ)
    (adverseIndexSet_nonzero d κ) k
  exact hspec

/-- Each right charge recovers `|d|` in the common unit. -/
theorem additiveRateSplit_right_spec (d p : Fin n → ℚ) (κ : ℝ)
    (h : ∀ j, d j = 0 → p j ≠ 0)
    (k : Fin (additiveRateSplit d p κ h).right.count) :
    (((additiveRateSplit d p κ h).right.weight k : ℕ) : ℚ) =
      ((additiveRateSplit d p κ h).denominator : ℚ) *
        |d ((favorableIndexSet d κ).orderEmbOfFin rfl k)| := by
  have hspec := chargeListOfFinset_spec d (favorableIndexSet d κ)
    (favorableIndexSet_nonzero d κ) k
  exact hspec

/-- Zero analytic field in any dimension, for trivial specs. -/
def zeroAnalyticField (a : ℕ) : BoundedAnalyticField a where
  domain := Set.univ
  domain_open := isOpen_univ
  value := fun _ => 0
  analytic := analyticOnNhd_const
  bound := 1
  bound_positive := one_pos
  bounded := fun _ _ => by simp
  real_values := fun _ _ => rfl

/-- Trivial additive-B spec over a rate split: zero field on the full space
with unit rooms. The frozen library chain consumes exactly this shape; the
letter's certificate matches it with a zero-field kernel. -/
def additiveBSpecOfSplit (R : AdditiveRateSplit) (p : ℕ) : AdditiveBSpec where
  slow := R.slow
  left := R.left
  right := R.right
  leftPower := R.leftPower
  rightPower := R.rightPower
  ordinaryDimension := p
  field := zeroAnalyticField _
  stateCenter := 0
  stateRadius := 1
  stateRadius_positive := one_pos
  parameterCenter := 0
  parameterRadius := 1
  parameterRadius_positive := one_pos
  profileRadius := 1
  profileRadius_positive := one_pos
  larger_room := fun _ _ _ _ _ _ _ _ _ _ => Set.mem_univ _
  zero_fast := fun _ _ _ _ _ _ => rfl

end Hilbert16.PowerAnnuli

#print axioms Hilbert16.PowerAnnuli.additiveRateSplit_slow_mem
#print axioms Hilbert16.PowerAnnuli.additiveRateSplit_left_spec
#print axioms Hilbert16.PowerAnnuli.additiveRateSplit_right_spec
#print axioms Hilbert16.PowerAnnuli.zeroAnalyticField
#print axioms Hilbert16.PowerAnnuli.additiveBSpecOfSplit
