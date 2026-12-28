import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Analytic endpoint-anchored powers in the bounded-action family -/

noncomputable section

namespace Hilbert16.TerminalModels

open Filter Set
open scoped Topology

/-- A fixed real power of a positive joint analytic argument is itself
jointly analytic on a neighborhood with the same independent arguments. -/
theorem analyticAt_positive_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) (r : ℝ) (hf : AnalyticAt ℝ f x) (hp : 0 < f x) :
    AnalyticAt ℝ (fun y => (f y) ^ r) x := by
  have hlog : AnalyticAt ℝ (fun y => Real.log (f y)) x := (analyticAt_log hp).comp hf
  have ha : AnalyticAt ℝ (fun y => Real.exp (Real.log (f y) * r)) x :=
    (hlog.mul analyticAt_const).rexp'
  have hnear : ∀ᶠ y in 𝓝 x, 0 < f y := hf.continuousAt.tendsto.eventually (Ioi_mem_nhds hp)
  apply ha.congr
  filter_upwards [hnear] with y hy
  exact (Real.rpow_def_of_pos hy r).symm

def boundedActionStartProfile (r : ℝ) (w : (ℝ × ℝ) × ℝ) : ℝ :=
  boundedActionTime w.1 w.2 ^ r

def boundedActionEndProfile (r : ℝ) (w : (ℝ × ℝ) × ℝ) : ℝ :=
  (boundedActionTime w.1 w.2 / (1 + w.1.2)) ^ r

def boundedActionProfileDomain : Set ((ℝ × ℝ) × ℝ) :=
  {w | w ∈ boundedActionTimeDomain ∧ 0 < 1 + w.1.2}

theorem boundedActionProfileDomain_open : IsOpen boundedActionProfileDomain := by
  have hc : Continuous (fun w : (ℝ × ℝ) × ℝ => 1 + w.1.2) := by fun_prop
  exact boundedActionTimeDomain_open.inter (isOpen_lt continuous_const hc)

/-- The actual start-anchored powers are analytic on the whole independent
action-time domain. Source: 10-terminal.tex:333–347. -/
theorem analyticOnNhd_boundedActionStartProfile (r : ℝ) :
    AnalyticOnNhd ℝ (boundedActionStartProfile r) boundedActionTimeDomain := by
  intro w hw
  have hs := boundedActionCoordinate_spec (boundedActionArgument w) hw
  exact analyticAt_positive_rpow _ w r (analyticOnNhd_boundedActionTime w hw)
    (lt_trans (by norm_num) hs.1)

/-- The actual end-anchored powers retain the independent ratio argument
and extend analytically through zero ratio-clock length.
Source: 10-terminal.tex:333–347. -/
theorem analyticOnNhd_boundedActionEndProfile (r : ℝ) :
    AnalyticOnNhd ℝ (boundedActionEndProfile r) boundedActionProfileDomain := by
  intro w hw
  have hp : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => z.1) w := analyticAt_fst
  have hM : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => z.1.2) w :=
    (analyticAt_snd (𝕜 := ℝ) (p := w.1)).comp hp
  have hden : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => 1 + z.1.2) w :=
    analyticAt_const.add hM
  have hs := boundedActionCoordinate_spec (boundedActionArgument w) hw.1
  exact analyticAt_positive_rpow _ w r
    ((analyticOnNhd_boundedActionTime w hw.1).div hden hw.2.ne')
    (div_pos (lt_trans (by norm_num) hs.1) hw.2)

theorem boundedActionProfileDomain_physical (delta M s : ℝ)
    (hd : |delta| < 1 / 4) (hM : 0 ≤ M) (hs : s ∈ Icc (0 : ℝ) 1) :
    ((delta, M), s) ∈ boundedActionProfileDomain := by
  refine ⟨⟨hd, ?_⟩, ?_⟩
  · change (3 / 4 : ℝ) < 1 + M * s
    nlinarith only [mul_nonneg hM hs.1]
  · change (0 : ℝ) < 1 + M
    linarith only [hM]

theorem boundedActionProfiles_zero (delta s r : ℝ) (hd : |delta| < 1 / 4) :
    boundedActionStartProfile r ((delta, 0), s) = 1 ∧
      boundedActionEndProfile r ((delta, 0), s) = 1 := by
  simp [boundedActionStartProfile, boundedActionEndProfile, boundedActionTime_zero delta s hd]

theorem boundedActionForcingCoefficient_zero (delta s : ℝ) :
    boundedActionForcingCoefficient ((delta, 0), s) = 0 := by
  simp [boundedActionForcingCoefficient]

#print axioms analyticOnNhd_boundedActionStartProfile
#print axioms analyticOnNhd_boundedActionEndProfile

end Hilbert16.TerminalModels
