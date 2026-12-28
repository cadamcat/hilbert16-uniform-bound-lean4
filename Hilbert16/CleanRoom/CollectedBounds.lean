import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.CenterOrders
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentBound
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
/-! # The factors of a two-sided moderate product

Each admissible factor has an upper bound. A lower bound
for the product and the upper bound for the other factor
give the missing lower bound. Thus a monomial of unbounded
positive order cannot enter a charged product by cancellation
against an admissible factor.
Source: `05-elimination.tex:69–82,283–306,419–423,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem Factors.moderate.of_upper {m : ℕ} {a : ℕ → Space m} {ρ : ℕ → ℝ} {ν : Space m}
    (units : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) (pos : upper ν a ρ)
    (neg : upper (-ν) a ρ) : moderate ν a ρ := by
  obtain ⟨N, high⟩ := pos
  obtain ⟨M, low⟩ := neg
  refine ⟨max N M, ?_⟩
  filter_upwards [units, high, low] with i hi hp hn
  rw [exponential_neg] at hp
  rw [neg_neg] at hn
  exact ⟨(pow_le_pow_of_le_one hi.1.le hi.2 (le_max_right _ _)).trans hn,
    (pow_le_pow_of_le_one hi.1.le hi.2 (le_max_left _ _)).trans hp⟩

namespace LiftRequest

variable {T : Type} {m n k e r M : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {α β : Space M}

theorem centerCharge.of_sum (calculus : Packages.FormulaPacketClosure source)
    (left : R.admissibleOrder α) (right : R.admissibleOrder β)
    (sum : R.centerCharge (α + β)) : R.centerCharge α ∧ R.centerCharge β := by
  have units := (R.reference_scale calculus).1
  have pos := units.mono fun _ h => h.1.le
  constructor
  · intro eq
    subst M
    have low := (sum.neg rfl).upper_bound.add right.upper pos
    change Factors.upper (-(α + β) + β) _ _ at low
    rw [show -(α + β) + β = -α by abel] at low
    exact Factors.moderate.of_upper units left.upper low
  · intro eq
    subst M
    have low := (sum.neg rfl).upper_bound.add left.upper pos
    change Factors.upper (-(α + β) + α) _ _ at low
    rw [show -(α + β) + α = -β by abel] at low
    exact Factors.moderate.of_upper units right.upper low

#print axioms Factors.moderate.of_upper
#print axioms centerCharge.of_sum

end LiftRequest
end Hilbert16.CleanRoom
