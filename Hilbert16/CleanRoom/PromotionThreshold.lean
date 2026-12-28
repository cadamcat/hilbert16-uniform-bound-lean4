import Hilbert16.CleanRoom.CalibratedPowers
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectionPowers
import Hilbert16.CleanRoom.InitialPowers
import Hilbert16.CleanRoom.PromotedComparisons
import Hilbert16.CleanRoom.PromotionLinear
import Hilbert16.CleanRoom.ThicknessLinear
/-! # The orders fixed before choosing a promotion family

The lower inverse is used twice and the width once. Choose the
available radius, both sets of inverse powers and the threshold
for the inverse-record and calibration errors from the old powers.
The finite comparison depth may still increase with the requested
accuracy.
Source: `05-elimination.tex:184–200,245–252,334–400,847–864`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def liftRadius (old : Powers) : ℕ := max old.availableSource (old.inverseJacobian + 1)

def promotionLoss (old : Powers) : ℕ := 2 * old.inverseJacobian + 1

def promotionInitial (old : Powers) (order : ℕ) :=
  Layout.comparisonPowers (max order 1) (liftRadius old) (promotionLoss old)

def promotionOutput (old : Powers) (order : ℕ) :=
  Layout.correctionPowers order (liftRadius old) (promotionInitial old order)

def promotionDepth (old : Powers) (order precision : ℕ) :=
  comparisonPower old (promotionInitial old order) (promotionOutput old order) (liftRadius old) precision

def promotionThreshold (old : Powers) (order : ℕ) : ℕ :=
  max (promotionLoss old) (promotionDepth old order 0) + 1

def promotionBudget (old : Powers) (order precision : ℕ) : ℕ :=
  max (promotionLoss old + 2) (order + (promotionDepth old order precision + 1))

theorem promotionThreshold_pays (old : Powers) (order precision : ℕ) :
    old.availableSource ≤ liftRadius old ∧ old.inverseJacobian < liftRadius old ∧
    promotionLoss old < promotionThreshold old order ∧
    promotionDepth old order 0 < promotionThreshold old order ∧
    promotionLoss old + 2 ≤ promotionBudget old order precision ∧
    order + (promotionDepth old order precision + 1) ≤ promotionBudget old order precision :=
  ⟨le_max_left _ _, Nat.lt_of_succ_le (le_max_right _ _),
    Nat.lt_succ_of_le (le_max_left _ _), Nat.lt_succ_of_le (le_max_right _ _),
    le_max_left _ _, le_max_right _ _⟩

theorem promotion_error_small {ρ : ℕ → ℝ} {a t : ℕ} (depth : 2 * a + 1 < t)
    (lim : Tendsto ρ atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < ρ i)
    (D K : ℝ) :
    ∀ᶠ i in atTop, D * (K * ρ i ^ t) ≤ (ρ i ^ a) ^ 2 * ρ i / 2 := by
  simpa only [Nat.mul_comm 2 a, pow_mul, pow_one] using
    (thickness_error_small (a := 2 * a) (p := 1) depth lim pos D K)

#print axioms promotionThreshold
#print axioms promotionBudget
#print axioms promotionThreshold_pays
#print axioms promotion_error_small

end Hilbert16.CleanRoom.LiftRequest
