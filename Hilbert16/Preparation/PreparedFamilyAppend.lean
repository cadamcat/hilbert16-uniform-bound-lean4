import Mathlib.Analysis.Analytic.Constructions
import Hilbert16.Preparation.Statements
/-!
# Combining prepared families with a common center

When two preparation centers agree on the parameter base, their bounded
argument tuples can be concatenated. Composing each analytic unit with
its coordinate block gives a common unit neighborhood for both families.
-/

namespace Hilbert16.Preparation

open Set

/-- Families with equal centers on their parameter base have common prepared data. -/
def PreparedFamily.append
    {n N M : ℕ} {C : Set (Space (n + 1))}
    {f : Fin N → Space (n + 1) → ℝ}
    {g : Fin M → Space (n + 1) → ℝ}
    (P : PreparedFamily C f) (Q : PreparedFamily C g)
    (hcenter : EqOn P.center Q.center (parameterBase C)) :
    PreparedFamily C (Fin.append f g) := by
  let left : Space (P.argumentCount + Q.argumentCount) → Space P.argumentCount :=
    fun y j => y (j.castAdd Q.argumentCount)
  let right : Space (P.argumentCount + Q.argumentCount) → Space Q.argumentCount :=
    fun y j => y (j.natAdd P.argumentCount)
  have hbase (z : Space (n + 1)) (hz : z ∈ C) : Fin.init z ∈ parameterBase C := by
    refine ⟨z (Fin.last n), ?_⟩
    simpa only [Fin.snoc_init_self] using hz
  refine {
    center := P.center
    centerDefinable := P.centerDefinable
    centerAnalytic := P.centerAnalytic
    side := P.side
    sideSign := P.sideSign
    centerSign := P.centerSign
    centerClose := P.centerClose
    coefficient := Fin.append P.coefficient Q.coefficient
    coefficientDefinable := ?_
    coefficientAnalytic := ?_
    coefficientZero := ?_
    exponent := Fin.append P.exponent Q.exponent
    argumentCount := P.argumentCount + Q.argumentCount
    argumentCoefficient := Fin.append P.argumentCoefficient Q.argumentCoefficient
    argumentDefinable := ?_
    argumentAnalytic := ?_
    argumentExponent := Fin.append P.argumentExponent Q.argumentExponent
    unit := Fin.append (fun i y => P.unit i (left y)) (fun i y => Q.unit i (right y))
    unitNeighborhood := ?_
    boundedArguments := ?_
    representation := ?_ }
  · intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simpa only [Fin.append_left] using P.coefficientDefinable k
    · simpa only [Fin.append_right] using Q.coefficientDefinable k
  · intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simpa only [Fin.append_left] using P.coefficientAnalytic k
    · simpa only [Fin.append_right] using Q.coefficientAnalytic k
  · intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simpa only [Fin.append_left] using P.coefficientZero k
    · simpa only [Fin.append_right] using Q.coefficientZero k
  · intro j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simpa only [Fin.append_left] using P.argumentDefinable k
    · simpa only [Fin.append_right] using Q.argumentDefinable k
  · intro j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simpa only [Fin.append_left] using P.argumentAnalytic k
    · simpa only [Fin.append_right] using Q.argumentAnalytic k
  · obtain ⟨WP, hWP, hcubeP, hunitP⟩ := P.unitNeighborhood
    obtain ⟨WQ, hWQ, hcubeQ, hunitQ⟩ := Q.unitNeighborhood
    let W : Set (Space (P.argumentCount + Q.argumentCount)) :=
      {y | left y ∈ WP ∧ right y ∈ WQ}
    have hleft : Continuous left :=
      continuous_pi (fun j => continuous_apply (j.castAdd Q.argumentCount))
    have hright : Continuous right :=
      continuous_pi (fun j => continuous_apply (j.natAdd P.argumentCount))
    have hW : IsOpen W := (hWP.preimage hleft).inter (hWQ.preimage hright)
    have hleftA : AnalyticOnNhd ℝ left W := by
      apply AnalyticOnNhd.pi
      intro j
      exact (ContinuousLinearMap.proj (j.castAdd Q.argumentCount) :
        Space (P.argumentCount + Q.argumentCount) →L[ℝ] ℝ).analyticOnNhd W
    have hrightA : AnalyticOnNhd ℝ right W := by
      apply AnalyticOnNhd.pi
      intro j
      exact (ContinuousLinearMap.proj (j.natAdd P.argumentCount) :
        Space (P.argumentCount + Q.argumentCount) →L[ℝ] ℝ).analyticOnNhd W
    refine ⟨W, hW, ?_, ?_⟩
    · intro y hy
      constructor
      · apply hcubeP
        intro j
        exact hy (j.castAdd Q.argumentCount)
      · apply hcubeQ
        intro j
        exact hy (j.natAdd P.argumentCount)
    · intro i
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simp only [Fin.append_left]
        exact ⟨(hunitP k).1.comp hleftA (fun _ hy => hy.1),
          fun _ hy => (hunitP k).2 _ hy.1⟩
      · simp only [Fin.append_right]
        exact ⟨(hunitQ k).1.comp hrightA (fun _ hy => hy.2),
          fun _ hy => (hunitQ k).2 _ hy.2⟩
  · intro z hz j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simpa only [Fin.append_left] using P.boundedArguments z hz k
    · simpa only [Fin.append_right, hcenter (hbase z hz)] using Q.boundedArguments z hz k
  · intro i z hz
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simpa only [Fin.append_left, left] using P.representation k z hz
    · simpa only [Fin.append_right, right, hcenter (hbase z hz)] using Q.representation k z hz

end Hilbert16.Preparation
