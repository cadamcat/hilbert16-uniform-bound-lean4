import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Hilbert16.Flows.AnalyticReturn
import Hilbert16.Rotation.ParameterImplicit
import Hilbert16.TerminalModels.AnalyticDiagonalParameters
import Hilbert16.TerminalModels.AnalyticInverse
import Hilbert16.TerminalModels.CoordinateEuler
import Hilbert16.TerminalModels.MovingRootLinearization
import Hilbert16.TerminalModels.RootLinearization
import Hilbert16.TerminalModels.StateCoordinateInverse
/-! # The monotone action coordinate and exact bounded-ratio normalization -/

noncomputable section

namespace Hilbert16.TerminalModels

open Set

def additiveAction (q gamma w : ℝ) : ℝ := w + gamma * Real.log (w / q)

theorem hasDerivAt_additiveAction (q gamma w : ℝ) (hq : q ≠ 0) (hw : w ≠ 0) :
    HasDerivAt (additiveAction q gamma) (1 + gamma / w) w := by
  have hd := (hasDerivAt_id w).add
    ((((hasDerivAt_id w).div_const q).log (div_ne_zero hw hq)).const_mul gamma)
  have hd' : HasDerivAt (fun x => x + gamma * Real.log (x / q))
      (1 + gamma * ((1 / q) / (w / q))) w := by
    simpa only [Pi.add_def, id_eq] using! hd
  change HasDerivAt (fun x => x + gamma * Real.log (x / q)) (1 + gamma / w) w
  convert hd' using 1
  field_simp [hq, hw]

theorem additive_action_derivative_bounds (q gamma w : ℝ) (hq : 0 < q)
    (hqw : q ≤ w) (hgamma : |gamma| ≤ q / 2) :
    (1 / 2 : ℝ) ≤ 1 + gamma / w ∧ 1 + gamma / w ≤ 3 / 2 := by
  have hw : 0 < w := hq.trans_le hqw
  have habs : |gamma| ≤ w / 2 := hgamma.trans (by linarith only [hqw])
  have hu : gamma / w ≤ 1 / 2 := (div_le_iff₀ hw).mpr (by
    linarith only [habs, le_abs_self gamma])
  have hl : -(1 / 2 : ℝ) ≤ gamma / w := (le_div_iff₀ hw).mpr (by
    linarith only [habs, neg_abs_le gamma])
  constructor <;> linarith only [hl, hu]

/-- The action coordinate is strictly increasing on its full admitted ray.
Source: 10-terminal.tex:315–329. -/
theorem strictMonoOn_additiveAction (q gamma : ℝ) (hq : 0 < q)
    (hgamma : |gamma| ≤ q / 2) : StrictMonoOn (additiveAction q gamma) (Ici q) := by
  have hcont : ContinuousOn (additiveAction q gamma) (Ici q) := by
    intro w hw
    exact (hasDerivAt_additiveAction q gamma w hq.ne' (hq.trans_le hw).ne').continuousAt.continuousWithinAt
  apply strictMonoOn_of_deriv_pos (convex_Ici q) hcont
  intro w hw
  have hqw : q ≤ w := (interior_subset hw : w ∈ Ici q)
  rw [(hasDerivAt_additiveAction q gamma w hq.ne' (hq.trans_le hqw).ne').deriv]
  exact lt_of_lt_of_le (by norm_num) (additive_action_derivative_bounds q gamma w hq hqw hgamma).1

/-- Action length and original length have fixed comparable bounds on the
same interval. Source: 10-terminal.tex:315–329. -/
theorem additive_action_length_bounds (q gamma p : ℝ) (hq : 0 < q)
    (hqp : q ≤ p) (hgamma : |gamma| ≤ q / 2) :
    (1 / 2 : ℝ) * (p - q) ≤ additiveAction q gamma p - q ∧
      additiveAction q gamma p - q ≤ (3 / 2 : ℝ) * (p - q) := by
  have hqq : additiveAction q gamma q = q := by simp [additiveAction, div_self hq.ne']
  rcases eq_or_lt_of_le hqp with heq | hlt
  · subst p; simp [hqq]
  have hcont : ContinuousOn (additiveAction q gamma) (Icc q p) := by
    intro w hw
    exact (hasDerivAt_additiveAction q gamma w hq.ne'
      (hq.trans_le hw.1).ne').continuousAt.continuousWithinAt
  obtain ⟨w, hw, hslope⟩ := exists_hasDerivAt_eq_slope (additiveAction q gamma)
    (fun w => 1 + gamma / w) hlt hcont (fun w hw =>
      hasDerivAt_additiveAction q gamma w hq.ne' (hq.trans hw.1).ne')
  have hbounds := additive_action_derivative_bounds q gamma w hq hw.1.le hgamma
  rw [hslope, hqq] at hbounds
  exact ⟨(le_div_iff₀ (sub_pos.mpr hlt)).mp hbounds.1,
    (div_le_iff₀ (sub_pos.mpr hlt)).mp hbounds.2⟩

theorem additive_action_endpoint_bounds (q gamma p : ℝ) (hq : 0 < q)
    (hqp : q < p) (hgamma : |gamma| ≤ q / 2) :
    0 < additiveAction q gamma p - q ∧ p / 2 ≤ additiveAction q gamma p ∧
      additiveAction q gamma p ≤ 3 * p / 2 := by
  have h := additive_action_length_bounds q gamma p hq hqp.le hgamma
  constructor
  · nlinarith only [h.1, hqp]
  · constructor <;> linarith only [h.1, h.2, hq]

/-- This is the exact normalized implicit equation on a physical interval;
the original total action length is retained. Source: 10-terminal.tex:333–342. -/
theorem additive_action_normalization (q gamma w S : ℝ) (hq : q ≠ 0) (hS : S ≠ 0) :
    w / q + (gamma / q) * Real.log (w / q) =
      1 + (S / q) * ((additiveAction q gamma w - q) / S) := by
  dsimp only [additiveAction]
  field_simp [hq, hS]
  <;> ring

/-- Changing from the actual action clock to the bounded normalized clock
retains the exact independent forcing coefficient. Source: 10-terminal.tex:340–346. -/
theorem additive_bounded_action_field (q gamma w S sigma v forcing : ℝ)
    (hq : q ≠ 0) (hw : w ≠ 0) (hunit : w + gamma ≠ 0) :
    (S * w / (w + gamma)) * (sigma * (1 + gamma / w) * v + forcing / w) =
      sigma * S * v + ((S / q) / (w / q + gamma / q)) * forcing := by
  have hsum : w / q + gamma / q ≠ 0 := by
    rw [← add_div]
    exact div_ne_zero hunit hq
  field_simp [hq, hw, hunit, hsum]
  <;> ring

#print axioms strictMonoOn_additiveAction
#print axioms additive_action_length_bounds
#print axioms additive_action_normalization
#print axioms additive_bounded_action_field

end Hilbert16.TerminalModels
