import Hilbert16.AdditiveA.FiberParts
import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveA.Pending.LateralDomainNorm
import Hilbert16.AdditiveA.Pending.LateralFieldAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Analyticity of the linearized slope and of the quadratic remainder -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. By `lateral_field_analytic`, `Φ (x, v) := additiveAFieldValue G S upper q R x v`
is analytic on `W := {y | y.1 ∈ U ∧ ‖y.2‖ < S.stateRadius}` (open). Its state derivative is
`deriv (Φ (x, ·)) v = fderiv ℂ Φ (x, v) (0, 1)` (chain rule for `v ↦ (x, v)`), analytic on `W` by
`AnalyticOnNhd.fderiv` composed with the continuous linear evaluation at `(0, 1)`. The graph is
analytic with `‖graph x‖ ≤ S.stateRadius / 128`, so `x ↦ (x, graph x)` and
`(x, y) ↦ (x, graph x + y)` (for `‖y‖ < S.stateRadius / 2`) map into `W`; compose. The lateral
variable `x.2.1` is nonzero on `U` (`lateral_domain_norm`), so division is analytic. The slope
`additiveALinearSlope` adds `S.sign * (1 + profile)` (profiles analytic by
`lateral_field_analytic`). -/
/-- The linearized slope at an analytic small graph and the quadratic remainder around it are
analytic on the parameter domain (the remainder jointly with the state deviation on half the field's state disk). Source: `06-additive.tex:236–245,356–364`. -/
theorem fiber_remainder_analytic (S : AdditiveASpec) (G : AdditiveLateralGeometry)
    (hG : StandardGeometry G) (ρ η : ℝ) (upper : Bool) (q R : ℝ) (hq : G.threshold < q)
    (hR : 4 * q < R) (hfield : LateralFieldRoom S G ρ η) {graph : AdditiveLateralPoint S → ℂ}
    (hg : AnalyticOnNhd ℂ graph (additiveAParameterDomain G S ρ η upper q R))
    (hgs : ∀ x ∈ additiveAParameterDomain G S ρ η upper q R, ‖graph x‖ ≤ S.stateRadius / 128) :
    AnalyticOnNhd ℂ (fun x => additiveALinearSlope G S upper q R x (graph x))
        (additiveAParameterDomain G S ρ η upper q R) ∧
      AnalyticOnNhd ℂ (fun y : AdditiveLateralPoint S × ℂ =>
          fiberRemainder S G upper q R graph y.1 y.2)
        (additiveAParameterDomain G S ρ η upper q R ×ˢ Metric.ball 0 (S.stateRadius / 2)) := by
  let U := additiveAParameterDomain G S ρ η upper q R
  let W : Set (AdditiveLateralPoint S × ℂ) :=
    {y | y.1 ∈ U ∧ ‖y.2‖ < S.stateRadius}
  obtain ⟨hZopen, hΩopen, hAopen, hprofiles, hfield⟩ :=
    lateral_field_analytic S G ρ η upper q R hq hR hfield
  have hUopen : IsOpen U := by
    change IsOpen (G.innerRoom upper q R ×ˢ
      (G.domain upper q R ×ˢ radialProfileBox S.slow (complexify S.parameterCenter) ρ η R))
    exact hZopen.prod (hΩopen.prod hAopen)
  have hW_eq : W = U ×ˢ Metric.ball 0 S.stateRadius := by
    ext y
    simp [W, Metric.mem_ball, dist_zero_right]
  have hWopen : IsOpen W := by
    rw [hW_eq]
    exact hUopen.prod Metric.isOpen_ball
  have hfieldDeriv : AnalyticOnNhd ℂ
      (fun y : AdditiveLateralPoint S × ℂ =>
        fderiv ℂ (fun z : AdditiveLateralPoint S × ℂ =>
          additiveAFieldValue G S upper q R z.1 z.2) y) W :=
    hfield.fderiv_of_isOpen hWopen
  let v : AdditiveLateralPoint S × ℂ := (0, 1)
  have hfieldEval : AnalyticOnNhd ℂ
      (fun y : AdditiveLateralPoint S × ℂ =>
        fderiv ℂ (fun z : AdditiveLateralPoint S × ℂ =>
          additiveAFieldValue G S upper q R z.1 z.2) y v) W := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      ((ContinuousLinearMap.apply ℂ (Fₗ := ℂ) v).comp_analyticOnNhd hfieldDeriv)
  have hstateSlope : AnalyticOnNhd ℂ
      (fun y : AdditiveLateralPoint S × ℂ =>
        additiveAStateSlope G S upper q R y.1 y.2) W := by
    change AnalyticOnNhd ℂ
      (fun y : AdditiveLateralPoint S × ℂ =>
        deriv (fun z : ℂ => additiveAFieldValue G S upper q R y.1 z) y.2) W
    apply AnalyticOnNhd.congr hWopen hfieldEval
    intro y hy
    have hline : HasDerivAt (fun z : ℂ => (y.1, z)) v y.2 := by
      have hfirst : HasDerivAt (fun _ : ℂ => y.1) 0 y.2 :=
        hasDerivAt_const (x := y.2) (c := y.1)
      have hsecond : HasDerivAt (fun z : ℂ => z) 1 y.2 := hasDerivAt_id _
      simpa [v] using hfirst.prodMk hsecond
    have hderiv : deriv (fun z : ℂ => additiveAFieldValue G S upper q R y.1 z) y.2 =
        fderiv ℂ (fun z : AdditiveLateralPoint S × ℂ =>
          additiveAFieldValue G S upper q R z.1 z.2) y v := by
      rw [← fderiv_apply_one_eq_deriv]
      change (fderiv ℂ
        ((fun z : AdditiveLateralPoint S × ℂ =>
          additiveAFieldValue G S upper q R z.1 z.2) ∘
            (fun z : ℂ => (y.1, z))) y.2) 1 = _
      rw [fderiv_comp y.2 (hfield y hy).differentiableAt hline.differentiableAt]
      rw [ContinuousLinearMap.comp_apply, fderiv_apply_one_eq_deriv, hline.deriv]
    exact hderiv.symm
  have hq1 : 1 < q := G.threshold_large.trans hq
  have hwne : ∀ x ∈ U, x.2.1 ≠ 0 := by
    intro x hx
    apply norm_pos_iff.mp
    have hqpos : 0 < q / 256 := by positivity
    exact hqpos.trans (lateral_domain_norm G hG upper q R hq hR x.2.1 hx.2.1)
  constructor
  · intro x hx
    have hgraph : ‖graph x‖ < S.stateRadius := by
      have hsmall := hgs x hx
      nlinarith [S.stateRadius_positive]
    have hgraphPair : AnalyticAt ℂ (fun z : AdditiveLateralPoint S => (z, graph z)) x :=
      analyticAt_id.prod (hg x hx)
    have hgraphMem : ((x, graph x) : AdditiveLateralPoint S × ℂ) ∈ W :=
      ⟨hx, hgraph⟩
    have hstate : AnalyticAt ℂ
        (fun z : AdditiveLateralPoint S => additiveAStateSlope G S upper q R z (graph z)) x :=
      AnalyticAt.comp (g := fun z : AdditiveLateralPoint S × ℂ =>
        additiveAStateSlope G S upper q R z.1 z.2)
        (f := fun z : AdditiveLateralPoint S => (z, graph z))
        (hstateSlope (x, graph x) hgraphMem) hgraphPair
    have hprofile : AnalyticAt ℂ
        (fun z => lateralSlowProfiles G S.slow upper q R z (Fin.last S.slow.count)) x :=
      hprofiles (Fin.last S.slow.count) x hx
    have hbase : AnalyticAt ℂ
        (fun z => (S.sign : ℂ) *
          (1 + lateralSlowProfiles G S.slow upper q R z (Fin.last S.slow.count))) x :=
      analyticAt_const.mul (analyticAt_const.add hprofile)
    have hclock : AnalyticAt ℂ (fun z : AdditiveLateralPoint S => z.2.1) x :=
      analyticAt_fst.comp analyticAt_snd
    change AnalyticAt ℂ
      (fun z => (S.sign : ℂ) *
        (1 + lateralSlowProfiles G S.slow upper q R z (Fin.last S.slow.count)) +
        additiveAStateSlope G S upper q R z (graph z) / z.2.1) x
    exact hbase.add (hstate.div hclock (hwne x hx))
  · intro y hy
    have hy' : y.1 ∈ U ∧ ‖y.2‖ < S.stateRadius / 2 := by
      simpa [Metric.mem_ball] using hy
    rcases hy' with ⟨hyU, hyNorm⟩
    have hgraph : ‖graph y.1‖ < S.stateRadius / 4 := by
      have hsmall := hgs y.1 hyU
      nlinarith [S.stateRadius_positive]
    have hgraph0 : ‖graph y.1‖ < S.stateRadius := by
      nlinarith [hgraph, S.stateRadius_positive]
    have hgraphShift : ‖graph y.1 + y.2‖ < S.stateRadius := by
      have htriangle := norm_add_le (graph y.1) y.2
      nlinarith [htriangle, S.stateRadius_positive]
    have hpoint0 : ((y.1, graph y.1) : AdditiveLateralPoint S × ℂ) ∈ W :=
      ⟨hyU, hgraph0⟩
    have hpoint1 : ((y.1, graph y.1 + y.2) : AdditiveLateralPoint S × ℂ) ∈ W :=
      ⟨hyU, hgraphShift⟩
    have hmap0 : AnalyticAt ℂ
        (fun z : AdditiveLateralPoint S × ℂ => (z.1, graph z.1)) y := by
      exact analyticAt_fst.prod ((hg y.1 hyU).comp analyticAt_fst)
    have hmap1 : AnalyticAt ℂ
        (fun z : AdditiveLateralPoint S × ℂ => (z.1, graph z.1 + z.2)) y := by
      exact analyticAt_fst.prod (((hg y.1 hyU).comp analyticAt_fst).add analyticAt_snd)
    have hvalue0 : AnalyticAt ℂ
        (fun z : AdditiveLateralPoint S × ℂ =>
          additiveAFieldValue G S upper q R z.1 (graph z.1)) y :=
      AnalyticAt.comp (g := fun z : AdditiveLateralPoint S × ℂ =>
        additiveAFieldValue G S upper q R z.1 z.2)
        (f := fun z : AdditiveLateralPoint S × ℂ => (z.1, graph z.1))
        (hfield (y.1, graph y.1) hpoint0) hmap0
    have hvalue1 : AnalyticAt ℂ
        (fun z : AdditiveLateralPoint S × ℂ =>
          additiveAFieldValue G S upper q R z.1 (graph z.1 + z.2)) y :=
      AnalyticAt.comp (g := fun z : AdditiveLateralPoint S × ℂ =>
        additiveAFieldValue G S upper q R z.1 z.2)
        (f := fun z : AdditiveLateralPoint S × ℂ => (z.1, graph z.1 + z.2))
        (hfield (y.1, graph y.1 + y.2) hpoint1) hmap1
    have hstate0 : AnalyticAt ℂ
        (fun z : AdditiveLateralPoint S × ℂ =>
          additiveAStateSlope G S upper q R z.1 (graph z.1)) y :=
      AnalyticAt.comp (g := fun z : AdditiveLateralPoint S × ℂ =>
        additiveAStateSlope G S upper q R z.1 z.2)
        (f := fun z : AdditiveLateralPoint S × ℂ => (z.1, graph z.1))
        (hstateSlope (y.1, graph y.1) hpoint0) hmap0
    have hclock : AnalyticAt ℂ (fun z : AdditiveLateralPoint S × ℂ => z.1.2.1) y :=
      analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
    change AnalyticAt ℂ
      (fun z : AdditiveLateralPoint S × ℂ =>
        (additiveAFieldValue G S upper q R z.1 (graph z.1 + z.2) -
          additiveAFieldValue G S upper q R z.1 (graph z.1) -
          additiveAStateSlope G S upper q R z.1 (graph z.1) * z.2) / z.1.2.1) y
    exact (hvalue1.sub hvalue0).sub (hstate0.mul analyticAt_snd) |>.div hclock
      (hwne y.1 hyU)

end Hilbert16.AdditiveA
