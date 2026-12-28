import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.PowerAnnuli.PowerProfileBounds
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.MultiplicativeProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SlowScale
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.StateArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Jointly analytic independent additive arguments

The scalar inverse and signed profiles depend analytically on the old
independent coordinates and a separate analytic input-state function.
Source: 10-terminal.tex:530–555,890–945,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.PowerAnnuli Hilbert16.TerminalModels Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

/-- The same positive action inverse is analytic at every admitted old
argument with a nonnegative analytic action coordinate. -/
theorem action_point_analytic {x : Space a} (hx : x ∈ K.domain)
    {u : Space a → ℝ} (hu : AnalyticAt ℝ u x) (hupos : 0 ≤ u x) :
    AnalyticAt ℝ (fun y => additiveBActionPoint C y (u y)) x := by
  have hm := additiveB_admitted_action_ratio C hx
  have hq := (innerMap C).analyticAt x
  have hδ := (deltaMap C).analyticAt x
  have hμ := hu.div hq hm.1.ne'
  have hdom : (((C.layout x).2.2.1, u x / (C.layout x).1), (1 : ℝ)) ∈
      boundedActionTimeDomain := by
    refine ⟨hm.2.1, ?_⟩
    change (3 / 4 : ℝ) < 1 + u x / (C.layout x).1 * 1
    have hnn := div_nonneg hupos hm.1.le
    linarith only [hnn]
  exact hq.mul ((analyticOnNhd_boundedActionTime _ hdom).comp
    (f := fun y : Space a => (((C.layout y).2.2.1, u y / (C.layout y).1), (1 : ℝ)))
    ((hδ.prod hμ).prod analyticAt_const))

/-- All independent segment coordinates are analytic with any analytic
state input. The original internal state is never used in this map. -/
theorem segmentStatePoint_analytic {x : Space a} (hx : x ∈ K.domain)
    (reference : ℝ) {s h z : Space a → ℝ}
    (hs : AnalyticAt ℝ s x) (hh : AnalyticAt ℝ h x) (hz : AnalyticAt ℝ z x)
    (hs₀ : 0 ≤ s x) (hh₀ : 0 ≤ h x) :
    AnalyticAt ℝ (fun y => segmentStatePoint C y reference (s y) (h y) (z y)) x := by
  have hm := additiveB_admitted_action_ratio C hx
  have hQpos : 0 < (C.layout x).2.1 := by
    have hb := (lt_div_iff₀ hm.1).mp hm.2.2
    linarith only [hb, hm.1]
  have hq := (innerMap C).analyticAt x
  have hQ := (outerMap C).analyticAt x
  have hδ := (deltaMap C).analyticAt x
  have hχ := (slowMap C).analyticAt x
  have he := (leftMap C).analyticAt x
  have hd := (rightMap C).analyticAt x
  have hη := (parameterMap C).analyticAt x
  have hv₀ := action_point_analytic C hx hs hs₀
  have hv₁ := action_point_analytic C hx (hs.add hh) (add_nonneg hs₀ hh₀)
  have hv₀pos := action_point_positive C hx hs₀
  have hv₁pos := action_point_positive C hx (add_nonneg hs₀ hh₀)
  have hX (v : Space a → ℝ) (hv : AnalyticAt ℝ v x) (hvp : 0 < v x) :
      AnalyticAt ℝ (fun y => slowProfiles S.slow (C.layout y).1 (C.layout y).2.1
        (v y) (C.layout y).2.2.2.1) x := by
    apply AnalyticAt.pi
    intro i
    exact (slowProfiles_analyticAt S.slow _ i hm.1 hQpos hvp).comp
      (hq.prod (hQ.prod (hv.prod hχ)))
  have hX₀ := hX _ hv₀ hv₀pos
  have hX₁ := hX _ hv₁ hv₁pos
  have hslow : AnalyticAt ℝ (fun y i => if S.slow.exponent i < 0 then
      slowProfiles S.slow (C.layout y).1 (C.layout y).2.1 (additiveBActionPoint C y (s y))
        (C.layout y).2.2.2.1 i
      else slowProfiles S.slow (C.layout y).1 (C.layout y).2.1
        (additiveBActionPoint C y (s y + h y)) (C.layout y).2.2.2.1 i) x := by
    apply AnalyticAt.pi
    intro i
    split_ifs
    · exact ((ContinuousLinearMap.proj i).analyticAt _).comp hX₀
    · exact ((ContinuousLinearMap.proj i).analyticAt _).comp hX₁
  have hE : AnalyticAt ℝ (fun y => additiveLeftProfiles S.left S.leftPower
      (C.layout y).1 (C.layout y).2.2.1 (additiveBActionPoint C y (s y))
        (C.layout y).2.2.2.2.1) x := by
    apply AnalyticAt.pi
    intro i
    exact (leftProfiles_analyticAt S.left S.leftPower _ i hm.1 hv₀pos).comp
      (hq.prod (hδ.prod (hv₀.prod he)))
  have hH : AnalyticAt ℝ (fun y => additiveRightProfiles S.right S.rightPower
      (C.layout y).1 (C.layout y).2.1 (C.layout y).2.2.1
        (additiveBActionPoint C y (s y + h y)) (C.layout y).2.2.2.2.2.1) x := by
    apply AnalyticAt.pi
    intro i
    exact (rightProfiles_analyticAt S.right S.rightPower _ i hm.1 hQpos hv₁pos).comp
      (hq.prod (hQ.prod (hδ.prod (hv₁.prod hd))))
  have hparam : AnalyticAt ℝ (fun y => normalCenter S
      (fun i => if S.slow.exponent i < 0 then slowProfiles S.slow (C.layout y).1
        (C.layout y).2.1 (additiveBActionPoint C y (s y)) (C.layout y).2.2.2.1 i
      else slowProfiles S.slow (C.layout y).1 (C.layout y).2.1
        (additiveBActionPoint C y (s y + h y)) (C.layout y).2.2.2.1 i)
      (C.layout y).2.2.2.2.2.2.2 ((C.layout y).2.2.1 /
        (additiveBActionPoint C y (s y) / (C.layout y).1))
      (h y / additiveBActionPoint C y (s y))) x := by
    have hlocalδ := hδ.div (hv₀.div hq hm.1.ne') (div_pos hv₀pos hm.1).ne'
    have hlocalM := hh.div hv₀ hv₀pos.ne'
    apply AnalyticAt.pi
    intro i
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa only [normalCenter, Fin.append_left] using!
          ((ContinuousLinearMap.proj j).analyticAt _).comp hslow
      · simpa only [normalCenter, Fin.append_right, Fin.append_left] using!
          ((ContinuousLinearMap.proj j).analyticAt _).comp hη
    · fin_cases k
      · simpa [normalCenter] using! hlocalδ
      · simpa [normalCenter] using! hlocalM
  exact ((layerEquiv S.left.count S.right.count (parameterCount S)).symm.toContinuousLinearMap.analyticAt _).comp
    (hh.prod (hE.prod (hH.prod ((hz.sub analyticAt_const).prod hparam))))

/-- The full multiplicative tuple is analytic with an independent analytic
input state; its scalar scale is fixed and all old amplitudes stay free. -/
theorem multiplicativeStateArgument_analytic (c : ℝ) {x : Space a}
    {z : Space a → ℝ} (hz : AnalyticAt ℝ z x) :
    AnalyticAt ℝ (fun y => multiplicativeStateArgument C c y (z y)) x := by
  have hq := (innerMap C).analyticAt x
  have hQ := (outerMap C).analyticAt x
  have hδ := (deltaMap C).analyticAt x
  have hχ := (slowMap C).analyticAt x
  have he := (leftMap C).analyticAt x
  have hd := (rightMap C).analyticAt x
  have hη := (parameterMap C).analyticAt x
  have hslow : AnalyticAt ℝ (fun y => multiplicativeSlow S.slow c (C.layout y).2.2.2.1) x := by
    apply AnalyticAt.pi
    intro i
    exact (((ContinuousLinearMap.proj i).analyticAt _).comp hχ).mul analyticAt_const
  have hleft : AnalyticAt ℝ (fun y => multiplicativeLeft S.left S.leftPower
      (C.layout y).1 (C.layout y).2.2.1 c (C.layout y).2.2.2.2.1) x := by
    apply AnalyticAt.pi
    intro i
    have ha : AnalyticAt ℝ (fun y : Space a => c * (C.layout y).1 - (C.layout y).1 +
        (C.layout y).2.2.1 * (C.layout y).1 * Real.log c) x :=
      ((analyticAt_const.mul hq).sub hq).add ((hδ.mul hq).mul analyticAt_const)
    exact ((((ContinuousLinearMap.proj i).analyticAt _).comp he).mul analyticAt_const).mul
      (analyticAt_const.mul ha).rexp'
  have hright : AnalyticAt ℝ (fun y => multiplicativeRight S.right S.rightPower
      (C.layout y).1 (C.layout y).2.1 (C.layout y).2.2.1 c (C.layout y).2.2.2.2.2.1) x := by
    apply AnalyticAt.pi
    intro i
    have ha : AnalyticAt ℝ (fun y : Space a => (C.layout y).2.1 - (C.layout y).2.1 / c -
        (C.layout y).2.2.1 * (C.layout y).1 * Real.log c) x :=
      (hQ.sub (hQ.div_const (c := c))).sub ((hδ.mul hq).mul analyticAt_const)
    exact ((((ContinuousLinearMap.proj i).analyticAt _).comp hd).mul analyticAt_const).mul
      (analyticAt_const.mul ha).rexp'
  exact ((additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension).symm.toContinuousLinearMap.analyticAt _).comp
    ((analyticAt_const.mul hq).prod ((hQ.div_const (c := c)).prod
      ((hδ.div_const (c := c)).prod (hslow.prod (hleft.prod (hright.prod (hz.prod hη)))))))

end Hilbert16.RawPackets.AdditiveBActionNormalization
