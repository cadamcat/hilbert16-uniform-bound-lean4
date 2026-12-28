import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.BoundedActionTime
import Hilbert16.TerminalModels.ComplexActionInverse
import Hilbert16.TerminalModels.ComplexActionUniqueness
/-! # Holomorphic action time and its exact real restriction -/

noncomputable section

namespace Hilbert16.TerminalModels

open Set

def complexActionArgument (w : (ℂ × ℂ) × ℂ) : ℂ × ℂ :=
  (w.1.1, 1 + w.1.2 * w.2)

theorem analyticAt_complexActionArgument (w : (ℂ × ℂ) × ℂ) :
    AnalyticAt ℂ complexActionArgument w := by
  have hd : AnalyticAt ℂ (fun z : (ℂ × ℂ) × ℂ => z.1.1) w :=
    analyticAt_fst.comp analyticAt_fst
  have hM : AnalyticAt ℂ (fun z : (ℂ × ℂ) × ℂ => z.1.2) w :=
    analyticAt_snd.comp analyticAt_fst
  exact hd.prod (analyticAt_const.add (hM.mul analyticAt_snd))

def complexActionTimeDomain : Set ((ℂ × ℂ) × ℂ) :=
  complexActionArgument ⁻¹' complexActionDomain ∩
    {w | (3 / 4 : ℝ) < (complexActionArgument w).2.re}

theorem complexActionTimeDomain_open : IsOpen complexActionTimeDomain := by
  have hc : Continuous complexActionArgument := continuous_iff_continuousAt.mpr
    (fun w => (analyticAt_complexActionArgument w).continuousAt)
  exact (complexActionDomain_open.preimage hc).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_snd.comp hc)))

def complexActionTime (w : (ℂ × ℂ) × ℂ) : ℂ :=
  complexActionCoordinate (complexActionArgument w)

theorem analyticOnNhd_complexActionTime :
    AnalyticOnNhd ℂ complexActionTime complexActionTimeDomain :=
  fun w hw => (analyticOnNhd_complexActionCoordinate _ hw.1).comp
    (analyticAt_complexActionArgument w)

theorem complexActionTime_halfPlane (w : (ℂ × ℂ) × ℂ) (hw : w ∈ complexActionTimeDomain) :
    (1 / 2 : ℝ) < (complexActionTime w).re :=
  (complexActionCoordinate_spec _ hw.1).1

theorem complexActionTime_divisor (w : (ℂ × ℂ) × ℂ) (hw : w ∈ complexActionTimeDomain) :
    complexActionTime w + w.1.1 ≠ 0 := by
  have hy := complexActionTime_halfPlane w hw
  have hd : ‖w.1.1‖ < 1 / 4 := hw.1.1
  have hδ := (abs_le.mp (Complex.abs_re_le_norm w.1.1)).1
  have hpos : 0 < (complexActionTime w + w.1.1).re := by
    rw [Complex.add_re]
    linarith only [hy, hd, hδ]
  intro hz
  rw [hz] at hpos
  exact (lt_irrefl 0) hpos

def complexActionForcingCoefficient (w : (ℂ × ℂ) × ℂ) : ℂ :=
  w.1.2 / (complexActionTime w + w.1.1)

theorem analyticOnNhd_complexActionForcingCoefficient :
    AnalyticOnNhd ℂ complexActionForcingCoefficient complexActionTimeDomain := by
  intro w hw
  have hd : AnalyticAt ℂ (fun z : (ℂ × ℂ) × ℂ => z.1.1) w :=
    analyticAt_fst.comp analyticAt_fst
  have hM : AnalyticAt ℂ (fun z : (ℂ × ℂ) × ℂ => z.1.2) w :=
    analyticAt_snd.comp analyticAt_fst
  exact hM.div ((analyticOnNhd_complexActionTime w hw).add hd) (complexActionTime_divisor w hw)

def actionComplexify (w : (ℝ × ℝ) × ℝ) : (ℂ × ℂ) × ℂ :=
  (((w.1.1 : ℂ), (w.1.2 : ℂ)), (w.2 : ℂ))

theorem complexActionTimeDomain_real_iff (w : (ℝ × ℝ) × ℝ) :
    actionComplexify w ∈ complexActionTimeDomain ↔ w ∈ boundedActionTimeDomain := by
  constructor
  · intro hw
    change |w.1.1| < 1 / 4 ∧ (3 / 4 : ℝ) < 1 + w.1.2 * w.2
    have ht : (3 / 4 : ℝ) < (1 + (w.1.2 : ℂ) * (w.2 : ℂ)).re := hw.2
    exact ⟨by simpa only [actionComplexify, complexActionArgument, Complex.norm_real,
      Real.norm_eq_abs] using hw.1.1,
      by simpa only [Complex.add_re,
        Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero] using ht⟩
  · intro hw
    change complexActionArgument (actionComplexify w) ∈ complexActionDomain ∧
      (3 / 4 : ℝ) < (complexActionArgument (actionComplexify w)).2.re
    refine ⟨?_, ?_⟩
    · simpa only [actionComplexify, complexActionArgument, boundedActionArgument,
        Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul] using
          complexActionDomain_real (boundedActionArgument w) hw
    · have ht : (3 / 4 : ℝ) < 1 + w.1.2 * w.2 := hw.2
      simpa only [actionComplexify, complexActionArgument, Complex.add_re,
        Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero] using ht

/-- The holomorphic family retains the same normalized positive time,
including both zero action length and zero ratio length.
Source: 10-terminal.tex:333–347. -/
theorem complexActionTime_real (w : (ℝ × ℝ) × ℝ) (hw : w ∈ boundedActionTimeDomain) :
    complexActionTime (actionComplexify w) = (boundedActionTime w.1 w.2 : ℂ) := by
  simpa only [complexActionTime, actionComplexify, complexActionArgument,
    boundedActionTime, boundedActionArgument, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_mul] using complexActionCoordinate_real (boundedActionArgument w) hw

theorem complexActionForcingCoefficient_real (w : (ℝ × ℝ) × ℝ)
    (hw : w ∈ boundedActionTimeDomain) :
    complexActionForcingCoefficient (actionComplexify w) =
      (boundedActionForcingCoefficient w : ℂ) := by
  unfold complexActionForcingCoefficient
  rw [complexActionTime_real w hw]
  simp only [actionComplexify, boundedActionForcingCoefficient, Complex.ofReal_div,
    Complex.ofReal_add]

#print axioms analyticOnNhd_complexActionTime
#print axioms complexActionTime_real
#print axioms complexActionForcingCoefficient_real

end Hilbert16.TerminalModels
