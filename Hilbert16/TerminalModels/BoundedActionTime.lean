import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.TerminalModels.BoundedActionInverse
/-! # The actual bounded-action time family through zero clock length -/

noncomputable section

namespace Hilbert16.TerminalModels

open Filter Set
open scoped Topology

def boundedActionArgument (w : (ℝ × ℝ) × ℝ) : ℝ × ℝ := (w.1.1, 1 + w.1.2 * w.2)

theorem analyticAt_boundedActionArgument (w : (ℝ × ℝ) × ℝ) :
    AnalyticAt ℝ boundedActionArgument w := by
  have hp : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => z.1) w := analyticAt_fst
  have hd : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => z.1.1) w :=
    (analyticAt_fst (𝕜 := ℝ) (p := w.1)).comp hp
  have hM : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => z.1.2) w :=
    (analyticAt_snd (𝕜 := ℝ) (p := w.1)).comp hp
  exact hd.prod (analyticAt_const.add (hM.mul analyticAt_snd))

def boundedActionTimeDomain : Set ((ℝ × ℝ) × ℝ) :=
  boundedActionArgument ⁻¹' boundedActionDomain

theorem boundedActionTimeDomain_open : IsOpen boundedActionTimeDomain := by
  have hc : Continuous boundedActionArgument := continuous_iff_continuousAt.mpr
    (fun w => (analyticAt_boundedActionArgument w).continuousAt)
  exact boundedActionDomain_open.preimage hc

def boundedActionTime (p : ℝ × ℝ) (s : ℝ) : ℝ :=
  boundedActionCoordinate (boundedActionArgument (p, s))

theorem analyticOnNhd_boundedActionTime :
    AnalyticOnNhd ℝ (fun w : (ℝ × ℝ) × ℝ => boundedActionTime w.1 w.2) boundedActionTimeDomain := by
  intro w hw
  exact (analyticOnNhd_boundedActionCoordinate (boundedActionArgument w) hw).comp
    (analyticAt_boundedActionArgument w)

/-- The normalized equation holds on a fixed open independent domain,
including zero clock length. Source: 10-terminal.tex:333–347. -/
theorem boundedActionTime_spec (delta M s : ℝ)
    (hd : |delta| < 1 / 4) (hu : 3 / 4 < 1 + M * s) :
    (1 / 2 : ℝ) < boundedActionTime (delta, M) s ∧
      boundedActionTime (delta, M) s + delta * Real.log (boundedActionTime (delta, M) s) =
        1 + M * s ∧
      (1 / 4 : ℝ) < boundedActionTime (delta, M) s + delta :=
  boundedActionCoordinate_spec (delta, 1 + M * s) ⟨hd, hu⟩

theorem boundedActionTime_zero (delta s : ℝ) (hd : |delta| < 1 / 4) :
    boundedActionTime (delta, 0) s = 1 := by
  simpa only [boundedActionTime, boundedActionArgument, zero_mul, add_zero] using
    boundedActionCoordinate_one delta hd

theorem boundedActionTime_ge_one (delta M s : ℝ)
    (hd : |delta| < 1 / 4) (hM : 0 ≤ M) (hs : 0 ≤ s) :
    1 ≤ boundedActionTime (delta, M) s := by
  exact boundedActionCoordinate_ge_one delta (1 + M * s) hd
    (by linarith only [mul_nonneg hM hs])

/-- The derivative of the SAME normalized positive inverse is exact.
Source: 10-terminal.tex:333–346. -/
theorem hasDerivAt_boundedActionTime (delta M s : ℝ)
    (hd : |delta| < 1 / 4) (hu : 3 / 4 < 1 + M * s) :
    HasDerivAt (boundedActionTime (delta, M))
      (M * boundedActionTime (delta, M) s / (boundedActionTime (delta, M) s + delta)) s := by
  have hy : AnalyticAt ℝ (boundedActionTime (delta, M)) s :=
    (analyticOnNhd_boundedActionTime ((delta, M), s) ⟨hd, hu⟩).comp
      (analyticAt_const.prod analyticAt_id)
  have hspec := boundedActionTime_spec delta M s hd hu
  have hyne : boundedActionTime (delta, M) s ≠ 0 :=
    (lt_trans (by norm_num) hspec.1).ne'
  have hunit : boundedActionTime (delta, M) s + delta ≠ 0 :=
    (lt_trans (by norm_num) hspec.2.2).ne'
  have hcont : Continuous (fun t : ℝ => 1 + M * t) := by fun_prop
  have hnear : ∀ᶠ t in 𝓝 s, 3 / 4 < 1 + M * t :=
    hcont.continuousAt.tendsto.eventually (Ioi_mem_nhds hu)
  have heq : (fun t => boundedActionTime (delta, M) t +
      delta * Real.log (boundedActionTime (delta, M) t)) =ᶠ[𝓝 s] (fun t => 1 + M * t) := by
    filter_upwards [hnear] with t ht
    exact (boundedActionTime_spec delta M t hd ht).2.1
  have hderivative := hy.differentiableAt.hasDerivAt.add
    ((hy.differentiableAt.hasDerivAt.log hyne).const_mul delta)
  have hlinear := ((hasDerivAt_id s).const_mul M).const_add (1 : ℝ)
  have hlinear' : HasDerivAt (fun t => boundedActionTime (delta, M) t +
      delta * Real.log (boundedActionTime (delta, M) t)) M s := by
    simpa only [mul_one] using! hlinear.congr_of_eventuallyEq heq
  have hD := hderivative.unique hlinear'
  have hDy : deriv (boundedActionTime (delta, M)) s =
      M * boundedActionTime (delta, M) s / (boundedActionTime (delta, M) s + delta) := by
    apply (eq_div_iff hunit).mpr
    field_simp [hyne] at hD
    nlinarith only [hD]
  simpa only [hDy] using hy.differentiableAt.hasDerivAt

def boundedActionForcingCoefficient (w : (ℝ × ℝ) × ℝ) : ℝ :=
  w.1.2 / (boundedActionTime w.1 w.2 + w.1.1)

theorem analyticOnNhd_boundedActionForcingCoefficient :
    AnalyticOnNhd ℝ boundedActionForcingCoefficient boundedActionTimeDomain := by
  intro w hw
  have hp : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => z.1) w := analyticAt_fst
  have hd : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => z.1.1) w :=
    (analyticAt_fst (𝕜 := ℝ) (p := w.1)).comp hp
  have hM : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => z.1.2) w :=
    (analyticAt_snd (𝕜 := ℝ) (p := w.1)).comp hp
  have hspec := boundedActionCoordinate_spec (boundedActionArgument w) hw
  exact hM.div ((analyticOnNhd_boundedActionTime w hw).add hd)
    (lt_trans (by norm_num) hspec.2.2).ne'

#print axioms analyticOnNhd_boundedActionTime
#print axioms hasDerivAt_boundedActionTime
#print axioms analyticOnNhd_boundedActionForcingCoefficient

end Hilbert16.TerminalModels
