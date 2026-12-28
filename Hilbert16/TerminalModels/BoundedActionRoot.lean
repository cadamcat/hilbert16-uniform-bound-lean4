import Mathlib.Topology.Order.IntermediateValue
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.TerminalModels.AdditiveActionCoordinate
/-! # The unique positive branch of the bounded-action implicit coordinate -/

noncomputable section

namespace Hilbert16.TerminalModels

open Set

def boundedLogAction (delta t : ℝ) : ℝ := Real.exp t + delta * t

theorem hasDerivAt_boundedLogAction (delta t : ℝ) :
    HasDerivAt (boundedLogAction delta) (Real.exp t + delta) t := by
  simpa only [boundedLogAction, Pi.add_def, mul_one] using!
    (Real.hasDerivAt_exp t).add ((hasDerivAt_id t).const_mul delta)

theorem exp_neg_log_two : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

theorem boundedLogAction_derivative_lower (delta t : ℝ) (hd : |delta| < 1 / 4)
    (ht : -Real.log 2 < t) : (1 / 4 : ℝ) < Real.exp t + delta := by
  have he : (1 / 2 : ℝ) < Real.exp t := by
    simpa only [exp_neg_log_two] using Real.exp_lt_exp.mpr ht
  have hdlo := (abs_lt.mp hd).1
  linarith only [he, hdlo]

theorem strictMonoOn_boundedLogAction (delta : ℝ) (hd : |delta| < 1 / 4) :
    StrictMonoOn (boundedLogAction delta) (Ioi (-Real.log 2)) := by
  have hc : Continuous (boundedLogAction delta) :=
    Real.continuous_exp.add (continuous_const.mul continuous_id)
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) hc.continuousOn
  intro t ht
  have ht' : -Real.log 2 < t := interior_subset ht
  rw [(hasDerivAt_boundedLogAction delta t).deriv]
  exact lt_trans (by norm_num) (boundedLogAction_derivative_lower delta t hd ht')

/-- On one fixed open domain of independent delta and target values, the
implicit logarithmic coordinate has exactly one root above `-log 2`.
This also supplies spare room below the physical positive branch.
Source: 10-terminal.tex:333–347. -/
theorem exists_unique_boundedLogAction_root (delta u : ℝ)
    (hd : |delta| < 1 / 4) (hu : 3 / 4 < u) :
    ∃! t : ℝ, -Real.log 2 < t ∧ boundedLogAction delta t = u := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogle : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [h]
  have hmul : |delta * Real.log 2| < 1 / 4 := by
    rw [abs_mul, abs_of_nonneg hlog]
    exact (mul_le_mul_of_nonneg_left hlogle (abs_nonneg delta)).trans_lt (by simpa using hd)
  have hleft : boundedLogAction delta (-Real.log 2) < u := by
    dsimp only [boundedLogAction]
    rw [exp_neg_log_two]
    have ha := neg_le_abs (delta * Real.log 2)
    nlinarith only [hmul, ha, hu]
  let T := 2 * u + 2
  have hTpos : 0 < T := by dsimp only [T]; linarith only [hu]
  have hLT : -Real.log 2 ≤ T := by linarith only [hlog, hTpos]
  have hdeltaT : -(1 / 4 : ℝ) * T ≤ delta * T :=
    mul_le_mul_of_nonneg_right (abs_lt.mp hd).1.le hTpos.le
  have hright : u ≤ boundedLogAction delta T := by
    have he := Real.add_one_le_exp T
    dsimp only [boundedLogAction]
    have hT : T = 2 * u + 2 := rfl
    nlinarith only [he, hdeltaT, hT, hu]
  have hc : Continuous (boundedLogAction delta) :=
    Real.continuous_exp.add (continuous_const.mul continuous_id)
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hLT hc.continuousOn ⟨hleft.le, hright⟩
  have htstrict : -Real.log 2 < t := by
    by_contra! hnot
    have he : t = -Real.log 2 := le_antisymm hnot ht.1
    rw [he] at heq
    linarith only [heq, hleft]
  refine ⟨t, ⟨htstrict, heq⟩, ?_⟩
  intro y hy
  exact (strictMonoOn_boundedLogAction delta hd).injOn hy.1 htstrict (hy.2.trans heq.symm)

def boundedLogActionRoot (delta u : ℝ) : ℝ :=
  if h : |delta| < 1 / 4 ∧ 3 / 4 < u then
    Classical.choose (exists_unique_boundedLogAction_root delta u h.1 h.2) else 0

theorem boundedLogActionRoot_spec (delta u : ℝ) (hd : |delta| < 1 / 4) (hu : 3 / 4 < u) :
    -Real.log 2 < boundedLogActionRoot delta u ∧
      boundedLogAction delta (boundedLogActionRoot delta u) = u := by
  rw [boundedLogActionRoot, dif_pos ⟨hd, hu⟩]
  exact (Classical.choose_spec (exists_unique_boundedLogAction_root delta u hd hu)).1

theorem boundedLogActionRoot_one (delta : ℝ) (hd : |delta| < 1 / 4) :
    boundedLogActionRoot delta 1 = 0 := by
  have hspec := boundedLogActionRoot_spec delta 1 hd (by norm_num)
  have hzero : -Real.log 2 < (0 : ℝ) := by
    have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith only [hlog]
  apply (strictMonoOn_boundedLogAction delta hd).injOn hspec.1 hzero
  simpa only [boundedLogAction, Real.exp_zero, mul_zero, add_zero] using hspec.2

#print axioms exists_unique_boundedLogAction_root
#print axioms boundedLogActionRoot_spec

end Hilbert16.TerminalModels
