import Hilbert16.CleanRoom.Calculus.AngularHeldContourNumbers
import Hilbert16.CleanRoom.Calculus.CleanupIsolationSchedule
import Hilbert16.CleanRoom.Calculus.NumberChainRates
import Hilbert16.CleanRoom.Calculus.NumberEarlierUpgrades
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.CleanRoom.Calculus.PositiveGaps
/-! # The prescribed numbers of a finite measured isolation

The old join rate and the new collar estimate pay the seams. Their
physical charge is combined with the original prefix-source charge.
The angles of the resulting finite calculation are selected before the
families. Source: 03-separation.tex:959–1115,1335–1427;
04-calculus.tex:417–429,504–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Separation

/-- The measured source floor uses the original source rate and the
smaller of the inherited and newly isolated seam rates. -/
def isolatedChildSourceRate (a eps gap earlier original parentJoin nextJoin : ℝ) : ℝ :=
  let seam := min (min parentJoin nextJoin / 4) (isolationRate a eps gap earlier)
  min (original / 2) ((min (seam / 2) 1) ^ 2)

/-- The source floor is positive at any fixed positive angle, and may
decrease when the angle becomes smaller. -/
theorem isolatedChildSourceRate_pos {a eps gap earlier original parentJoin nextJoin : ℝ}
    (eps0 : 0 < eps) (gap0 : 0 < gap) (earlier0 : 0 < earlier) (r0 : 0 < original)
    (parent0 : 0 < parentJoin) (next0 : 0 < nextJoin) :
    0 < isolatedChildSourceRate a eps gap earlier original parentJoin nextJoin := by
  have seam0 : 0 < min (min parentJoin nextJoin / 4) (isolationRate a eps gap earlier) :=
    lt_min (div_pos (lt_min parent0 next0) (by norm_num)) (isolationRate_pos eps0 gap0 earlier0)
  exact lt_min (half_pos r0) (pow_pos (lt_min (half_pos seam0) one_pos) _)

/-- Both floors in a measured upgrade can depend on the previously
selected joins. Each new sibling uses the actual nonlinear cost of
choosing its angle. -/
theorem exists_measuredIsolationSchedule (m : ℕ) (keys : Finset ℝ)
    (cap original parentJoin nextJoin : ℝ → ℝ)
    {gap previousAngle coefficient coefficientSum angleSum : ℝ}
    (gap0 : 0 < gap) (previous0 : 0 < previousAngle) (coef0 : 0 < coefficient)
    (coefSum0 : 0 ≤ coefficientSum) (angleSum0 : 0 ≤ angleSum)
    (cap0 : ∀ a, 0 < cap a) (source0 : ∀ a, 0 < original a)
    (parent0 : ∀ a, 0 < parentJoin a) (next0 : ∀ a, 0 < nextJoin a) :
    ∃ (angle rate priorRate : ℝ → ℝ) (angleFloor rateFloor : ℝ),
      0 < angleFloor ∧ 0 < rateFloor ∧
      (∀ a ∈ keys, angleFloor ≤ angle a ∧ angle a ≤ cap a ∧
        rateFloor ≤ rate a ∧ 0 < priorRate a ∧
        rate a ≤ weightedUpgradeRate m
          (isolatedChildSourceRate a (angle a) gap (priorRate a) (original a) (parentJoin a) (nextJoin a))
          (min previousAngle (angle a)) (3 * (Real.exp 1 + 1)) 6 coefficient coefficientSum angleSum) ∧
      ∀ a ∈ keys, ∀ b ∈ keys, b < a →
        2 * angle a ≤ angle b ∧ 4 * (a - b) * angle a ≤ rate b ∧
        rate a ≤ rate b / 2 ∧ priorRate a ≤ rate b / 2 := by
  let localRate a eps earlier := weightedUpgradeRate m
    (isolatedChildSourceRate a eps gap earlier (original a) (parentJoin a) (nextJoin a))
    (min previousAngle eps) (3 * (Real.exp 1 + 1)) 6 coefficient coefficientSum angleSum
  have local0 (a eps earlier : ℝ) (eps0 : 0 < eps) (earlier0 : 0 < earlier) :
      0 < localRate a eps earlier :=
    weightedUpgradeRate_pos m (isolatedChildSourceRate_pos eps0 gap0 earlier0 (source0 a) (parent0 a) (next0 a))
      (lt_min previous0 eps0) (by positivity) coef0 coefSum0 angleSum0
  obtain ⟨angle, rate, priorRate, localPaid, earlier⟩ :=
    exists_childIsolationRates_of_positive keys cap localRate cap0 local0
  obtain ⟨angleFloor, angle0, angleLow⟩ := exists_pos_le_of_finite
    (fun a : keys => angle a.val) (fun a => (localPaid a.val a.property).1)
  obtain ⟨rateFloor, rate0, rateLow⟩ := exists_pos_le_of_finite
    (fun a : keys => rate a.val) (fun a => (localPaid a.val a.property).2.2.1)
  refine ⟨angle, rate, priorRate, angleFloor, rateFloor, angle0, rate0, ?_, earlier⟩
  intro a ha
  obtain ⟨_, capLe, _, prior0, precision⟩ := localPaid a ha
  exact ⟨angleLow ⟨a, ha⟩, capLe, rateLow ⟨a, ha⟩, prior0, precision⟩

#print axioms exists_measuredIsolationSchedule

end Hilbert16.CleanRoom
