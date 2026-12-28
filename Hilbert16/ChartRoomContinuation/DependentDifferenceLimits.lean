import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.DependentLeadingLimits
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.FlagPaths.LeadingDifference
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.StripBackgrounds
/-! # Leading terms for gaps between dependent nodes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
  Hilbert16.InversePackets.DatumEstimates
open scoped Topology

open private affine_weighted_limit from Hilbert16.ChartRoomContinuation.DependentLeadingLimits

/-- The gap between two dependent logarithms is asymptotic to the
exponential of the first node with a nonzero coefficient difference.
The gap rate has the corresponding asymptotic after weighting by that
node's rate. For adjacent nodes the leading index is at least the later
node. Source: `02-flags.tex:366–385,409–424,493–501`,
`04-calculus.tex:755–784`. -/
theorem interpolatedPath_dependent_difference_limits
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} (t : PacketTest F n b R)
    (I : InterpolatedMember E t) (rules : FollowsFreeRules t.path)
    {d e : Fin m} (hd : d ∉ range F.freeNode) (he : e ∉ range F.freeNode) (hde : d < e) :
    ∃ j : Fin m, (∀ l, l < j → F.coefficient d l = F.coefficient e l) ∧
      0 < F.coefficient d j - F.coefficient e j ∧
      (e.val = d.val + 1 → e ≤ j) ∧
      Tendsto (fun u => (t.path.referenceLog d u - t.path.referenceLog e u) / t.path.scale j u)
        atTop (𝓝 (F.coefficient d j - F.coefficient e j)) ∧
      Tendsto (fun u => (t.path.rate d u - t.path.rate e u) / (t.path.scale j u * t.path.rate j u))
        atTop (𝓝 (F.coefficient d j - F.coefficient e j)) := by
  obtain ⟨A, _, _, _, _⟩ := rules
  obtain ⟨j, before, positive⟩ := exists_leading_difference A hd he hde
  let c (l : Fin m) := F.coefficient d l - F.coefficient e l
  let P := t.path
  let G := t.geometry
  let β (u : ℝ) := P.referenceBackground u d - P.referenceBackground u e
  have adjacent (hs : e.val = d.val + 1) : e ≤ j := by
    by_contra! h
    have hjd : j ≤ d := by omega
    rw [F.triangular d j hjd, F.triangular e j h.le, sub_zero] at positive
    exact (lt_irrefl 0) positive
  have smoothBg (l : Fin m) : Smooth (fun u => P.referenceBackground u l) := fun r =>
    (contDiff_pi.mp P.referenceBackground_smooth l).of_le (by exact_mod_cast le_top)
  have smoothβ : Smooth β := fun r => (smoothBg d r).sub (smoothBg e r)
  have smoothLog (l : Fin m) : Smooth (P.referenceLog l) := fun r =>
    (P.referenceLog_smooth l).of_le (by exact_mod_cast le_top)
  have stripDomain : I.formula.test.domain = interpolationStrip 1 :=
    I.formula.domain.trans (congrArg interpolationStrip I.strip_width)
  have analytic : AnalyticOnNhd ℂ I.formula.test.value (interpolationStrip 1) :=
    stripDomain ▸ I.formula.test.holomorphic
  obtain ⟨M, _, controls⟩ := chartPath_controlledBackgrounds_of_compact_strip E I.compact I.chart 1
  have bgBound (l : Fin m) (r : ℕ) (hr : r ≤ 2) :
      ∀ᶠ u in atTop, |iteratedDeriv r (fun w => P.referenceBackground w l) u| ≤ M := by
    obtain ⟨bg, bgDomain, _, bgReference, bound⟩ :=
      controls I.formula.test.value P analytic I.maps I.reference l
    have realEq : bg.reference = fun w => (P.referenceBackground w l : ℂ) := funext bgReference
    filter_upwards [eventually_gt_atTop P.start] with u hu
    have h := bg.real_jet_bound r hr u ⟨0, by rw [bgDomain]; simpa using hu⟩
    rw [realEq, realJet_eq_iteratedDeriv, norm_iteratedDeriv_ofReal (smoothBg l)] at h
    exact h.trans bound
  have βBound (r : ℕ) (hr : r ≤ 2) : ∀ᶠ u in atTop, |iteratedDeriv r β u| ≤ M + M := by
    filter_upwards [bgBound d r hr, bgBound e r hr] with u hdB heB
    change |iteratedDeriv r
      ((fun w => P.referenceBackground w d) - (fun w => P.referenceBackground w e)) u| ≤ _
    rw [iteratedDeriv_sub ((smoothBg d r).contDiffAt) ((smoothBg e r).contDiffAt)]
    exact (abs_sub _ _).trans (add_le_add hdB heB)
  have hval : ∀ᶠ u in atTop, |β u| ≤ M + M := by simpa using βBound 0 (by decide)
  have hderiv : ∀ᶠ u in atTop, |deriv β u| ≤ M + M := by
    simpa only [iteratedDeriv_one] using βBound 1 (by decide)
  have gap (u : ℝ) (hu : P.start < u) :
      P.referenceLog d u - P.referenceLog e u = affSum c P.referenceLog β u := by
    rw [P.dependent_agreement d u hu hd, P.dependent_agreement e u hu he]
    simp only [affSum, c, β, sub_mul, Finset.sum_sub_distrib]
    ring
  have gapRate (u : ℝ) (hu : P.start < u) :
      P.rate d u - P.rate e u = ∑ l, c l * (P.scale l u * P.rate l u) + deriv β u := by
    have derivGap := deriv_eq_of_eqOn gap hu
    rw [(hasDerivAt_affSum smoothLog smoothβ u).deriv] at derivGap
    have hd' := ((smoothLog d 1).differentiable (by norm_num) u).hasDerivAt
    have he' := ((smoothLog e 1).differentiable (by norm_num) u).hasDerivAt
    exact (hd'.sub he').deriv.symm.trans derivGap
  refine ⟨j, fun l h => sub_eq_zero.mp (before l h), positive, adjacent, ?_, ?_⟩
  · have limit := affine_weighted_limit G before (fun _ _ => 1)
      (Eventually.of_forall fun _ => le_rfl)
      (fun _ _ => Eventually.of_forall fun _ => ⟨zero_le_one, le_rfl⟩) hval
    refine limit.congr' ?_
    filter_upwards [eventually_gt_atTop P.start] with u hu
    simp only [mul_one]
    rw [gap u hu]
    rfl
  · have floor : ∀ᶠ u in atTop, 1 ≤ P.rate j u :=
      (G.rate_diverges j).eventually (eventually_ge_atTop 1)
    have order (l : Fin m) (h : j < l) :
        ∀ᶠ u in atTop, 0 ≤ P.rate l u ∧ P.rate l u ≤ P.rate j u := by
      filter_upwards [(G.rate_diverges l).eventually (eventually_ge_atTop 0),
        eventually_gt_atTop G.commonStart] with u hn hu
      exact ⟨hn, (G.real_rate_order true j j l u (by rwa [G.common_start true j]) h).le⟩
    refine (affine_weighted_limit G before P.rate floor order hderiv).congr' ?_
    filter_upwards [eventually_gt_atTop P.start] with u hu
    rw [gapRate u hu]

#print axioms interpolatedPath_dependent_difference_limits

end Hilbert16.FramePolynomial.ChartRoomAssembly
