import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.BoundedActionTime
import Hilbert16.TerminalModels.ComplexActionTime
/-! # Holomorphic endpoint-anchored action powers -/

noncomputable section

namespace Hilbert16.TerminalModels

open Set

def complexActionRatioDomain : Set ((ℂ × ℂ) × ℂ) :=
  complexActionTimeDomain ∩ {w | 0 < (1 + w.1.2).re}

theorem complexActionRatioDomain_open : IsOpen complexActionRatioDomain := by
  exact complexActionTimeDomain_open.inter
    (isOpen_lt continuous_const (by fun_prop))

def complexActionEndRatio (w : (ℂ × ℂ) × ℂ) : ℂ :=
  complexActionTime w / (1 + w.1.2)

theorem analyticOnNhd_complexActionEndRatio :
    AnalyticOnNhd ℂ complexActionEndRatio complexActionRatioDomain := by
  intro w hw
  have hM : AnalyticAt ℂ (fun z : (ℂ × ℂ) × ℂ => z.1.2) w :=
    analyticAt_snd.comp analyticAt_fst
  have hne : (1 : ℂ) + w.1.2 ≠ 0 := by
    intro hz
    have h : 0 < (1 + w.1.2).re := hw.2
    rw [hz] at h
    exact (lt_irrefl 0) h
  exact (analyticOnNhd_complexActionTime w hw.1).div (analyticAt_const.add hM) hne

def complexActionProfileDomain : Set ((ℂ × ℂ) × ℂ) :=
  complexActionRatioDomain ∩ {w | 0 < (complexActionEndRatio w).re}

theorem complexActionProfileDomain_open : IsOpen complexActionProfileDomain := by
  have hc : ContinuousOn (fun w => (complexActionEndRatio w).re) complexActionRatioDomain :=
    Complex.continuous_re.comp_continuousOn
      (fun w hw => (analyticOnNhd_complexActionEndRatio w hw).continuousAt.continuousWithinAt)
  exact hc.isOpen_inter_preimage complexActionRatioDomain_open isOpen_Ioi

def complexActionStartProfile (r : ℝ) (w : (ℂ × ℂ) × ℂ) : ℂ :=
  Complex.exp (Complex.log (complexActionTime w) * (r : ℂ))

def complexActionEndProfile (r : ℝ) (w : (ℂ × ℂ) × ℂ) : ℂ :=
  Complex.exp (Complex.log (complexActionEndRatio w) * (r : ℂ))

theorem analyticOnNhd_complexActionStartProfile (r : ℝ) :
    AnalyticOnNhd ℂ (complexActionStartProfile r) complexActionTimeDomain := by
  intro w hw
  exact (((analyticOnNhd_complexActionTime w hw).clog
    (Or.inl (lt_trans (by norm_num) (complexActionTime_halfPlane w hw)))).mul analyticAt_const).cexp

theorem analyticOnNhd_complexActionEndProfile (r : ℝ) :
    AnalyticOnNhd ℂ (complexActionEndProfile r) complexActionProfileDomain := by
  intro w hw
  exact (((analyticOnNhd_complexActionEndRatio w hw.1).clog
    (Or.inl hw.2)).mul analyticAt_const).cexp

theorem complexActionEndRatio_real (w : (ℝ × ℝ) × ℝ)
    (hw : w ∈ boundedActionTimeDomain) :
    complexActionEndRatio (actionComplexify w) =
      (boundedActionTime w.1 w.2 / (1 + w.1.2) : ℝ) := by
  unfold complexActionEndRatio
  rw [complexActionTime_real w hw]
  simp only [actionComplexify,
    Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one]

theorem complexActionProfileDomain_real (w : (ℝ × ℝ) × ℝ)
    (hw : w ∈ boundedActionProfileDomain) :
    actionComplexify w ∈ complexActionProfileDomain := by
  refine ⟨⟨(complexActionTimeDomain_real_iff w).mpr hw.1, ?_⟩, ?_⟩
  · change 0 < (1 + (w.1.2 : ℂ)).re
    simpa only [Complex.add_re, Complex.one_re, Complex.ofReal_re] using hw.2
  · change 0 < (complexActionEndRatio (actionComplexify w)).re
    rw [complexActionEndRatio_real w hw.1, Complex.ofReal_re]
    exact div_pos (lt_trans (by norm_num) (boundedActionCoordinate_spec
      (boundedActionArgument w) hw.1).1) hw.2

theorem complexActionStartProfile_real (r : ℝ) (w : (ℝ × ℝ) × ℝ)
    (hw : w ∈ boundedActionTimeDomain) :
    complexActionStartProfile r (actionComplexify w) = (boundedActionStartProfile r w : ℂ) := by
  have hy : 0 < boundedActionTime w.1 w.2 :=
    lt_trans (by norm_num) (boundedActionCoordinate_spec (boundedActionArgument w) hw).1
  rw [complexActionStartProfile, complexActionTime_real w hw,
    ← Complex.ofReal_log hy.le, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Real.rpow_def_of_pos hy]
  rfl

theorem complexActionEndProfile_real (r : ℝ) (w : (ℝ × ℝ) × ℝ)
    (hw : w ∈ boundedActionProfileDomain) :
    complexActionEndProfile r (actionComplexify w) = (boundedActionEndProfile r w : ℂ) := by
  have hy : 0 < boundedActionTime w.1 w.2 / (1 + w.1.2) :=
    div_pos (lt_trans (by norm_num) (boundedActionCoordinate_spec
      (boundedActionArgument w) hw.1).1) hw.2
  rw [complexActionEndProfile, complexActionEndRatio_real w hw.1,
    ← Complex.ofReal_log hy.le, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Real.rpow_def_of_pos hy]
  rfl

#print axioms analyticOnNhd_complexActionStartProfile
#print axioms analyticOnNhd_complexActionEndProfile
#print axioms complexActionStartProfile_real
#print axioms complexActionEndProfile_real

end Hilbert16.TerminalModels
