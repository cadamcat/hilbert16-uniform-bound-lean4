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
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealDependent
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.StripBackgrounds
/-! # Leading terms on selected chart paths -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
  Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- Later exponentials are negligible even after weighting by ordered
nonnegative rates. The bounded remainder has zero normalized limit. -/
private theorem affine_weighted_limit
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} (G : AngularGeometry P)
    {c : Fin m → ℝ} {lead : Fin m} (before : ∀ j, j < lead → c j = 0)
    (w : Fin m → ℝ → ℝ) (leadWeight : ∀ᶠ u in atTop, 1 ≤ w lead u)
    (laterWeight : ∀ j, lead < j → ∀ᶠ u in atTop, 0 ≤ w j u ∧ w j u ≤ w lead u)
    {β : ℝ → ℝ} {M : ℝ} (bounded : ∀ᶠ u in atTop, |β u| ≤ M) :
    Tendsto (fun u => ((∑ j, c j * (P.scale j u * w j u)) + β u) /
      (P.scale lead u * w lead u)) atTop (𝓝 (c lead)) := by
  classical
  have diverges : Tendsto (fun u => P.scale lead u * w lead u) atTop atTop := by
    refine tendsto_atTop_mono' _ (leadWeight.mono fun u hu => ?_)
      (Real.tendsto_exp_atTop.comp (G.reference_diverges lead))
    exact le_mul_of_one_le_right (Real.exp_pos (P.referenceLog lead u)).le hu
  have remainder : Tendsto (fun u => β u / (P.scale lead u * w lead u)) atTop (𝓝 0) := by
    have majorant : Tendsto (fun u => M / (P.scale lead u * w lead u)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop diverges
    refine squeeze_zero_norm' ?_ majorant
    filter_upwards [bounded, leadWeight] with u hu hw
    have positive : 0 < P.scale lead u * w lead u :=
      mul_pos (Real.exp_pos _) (zero_lt_one.trans_le hw)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos positive]
    exact div_le_div_of_nonneg_right hu positive.le
  let limit : Fin m → ℝ := fun j => if j = lead then c lead else 0
  have term (j : Fin m) : Tendsto (fun u => c j * (P.scale j u * w j u) /
      (P.scale lead u * w lead u)) atTop (𝓝 (limit j)) := by
    obtain hj | hj | hj := lt_trichotomy j lead
    · simp [limit, hj.ne, before j hj]
    · subst j
      have eq : (fun _ : ℝ => c lead) =ᶠ[atTop]
          (fun u => c lead * (P.scale lead u * w lead u) / (P.scale lead u * w lead u)) := by
        filter_upwards [leadWeight] with u hu
        have positive : 0 < P.scale lead u * w lead u :=
          mul_pos (Real.exp_pos _) (zero_lt_one.trans_le hu)
        simp [positive.ne']
      simpa [limit] using tendsto_const_nhds.congr' eq
    · have ratio : Tendsto (fun u => P.scale j u / P.scale lead u) atTop (𝓝 0) := by
        convert Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (G.gap_diverges lead j hj)) using 1
        funext u
        simp only [Function.comp_apply]
        rw [FreePath.scale, FreePath.scale, ← Real.exp_sub, neg_sub]
      have weighted : Tendsto (fun u => (P.scale j u * w j u) /
          (P.scale lead u * w lead u)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ ratio
        filter_upwards [leadWeight, laterWeight j hj] with u hw ⟨nonneg, ordered⟩
        have hlead : 0 < w lead u := zero_lt_one.trans_le hw
        have hn : 0 ≤ P.scale j u / P.scale lead u :=
          div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
        rw [Real.norm_eq_abs, mul_div_mul_comm, abs_mul, abs_of_nonneg hn,
          abs_of_nonneg (div_nonneg nonneg hlead.le)]
        exact mul_le_of_le_one_right hn ((div_le_one hlead).2 ordered)
      simpa [limit, hj.ne', ← mul_div_assoc] using
        (tendsto_const_nhds (x := c j)).mul weighted
  have sumLimit : (∑ j, limit j) = c lead := by
    simp [limit]
  have sum := tendsto_finsetSum Finset.univ (fun j _ => term j)
  rw [sumLimit] at sum
  simpa only [add_div, Finset.sum_div, add_zero] using sum.add remainder

/-- On the selected interpolant, the real logarithm of a dependent node and
its rate have the same normalized leading coefficient. The actual compact
chart range supplies the bounded background and its first derivative.
Source: `02-flags.tex:366–385,409–424`, `04-calculus.tex:755–784`. -/
theorem interpolatedPath_dependent_limits
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} (t : PacketTest F n b R)
    (I : InterpolatedMember E t) {d j : Fin m} (child : LeadingChild F d j) :
    Tendsto (fun u => t.path.referenceLog d u / t.path.scale j u)
      atTop (𝓝 (F.coefficient d j)) ∧
    Tendsto (fun u => t.path.rate d u / (t.path.scale j u * t.path.rate j u))
      atTop (𝓝 (F.coefficient d j)) := by
  let P := t.path
  let G := t.geometry
  let β : ℝ → ℝ := fun u => P.referenceBackground u d
  have βsmooth : Smooth β := fun a =>
    (contDiff_pi.mp P.referenceBackground_smooth d).of_le (by exact_mod_cast le_top)
  have fSmooth (l : Fin m) : Smooth (P.referenceLog l) := fun a =>
    (P.referenceLog_smooth l).of_le (by exact_mod_cast le_top)
  have stripDomain : I.formula.test.domain = interpolationStrip 1 :=
    I.formula.domain.trans (congrArg interpolationStrip I.strip_width)
  have stripAnalytic : AnalyticOnNhd ℂ I.formula.test.value (interpolationStrip 1) :=
    stripDomain ▸ I.formula.test.holomorphic
  obtain ⟨M, _, controls⟩ := chartPath_controlledBackgrounds_of_compact_strip E I.compact I.chart 1
  obtain ⟨bg, bgDomain, _, bgReference, bgBound⟩ :=
    controls I.formula.test.value P stripAnalytic I.maps I.reference d
  have ref : bg.reference = fun u => (β u : ℂ) := funext bgReference
  have jet (a : ℕ) (ha : a ≤ 2) :
      ∀ᶠ u in atTop, |iteratedDeriv a β u| ≤ M := by
    filter_upwards [eventually_gt_atTop P.start] with u hu
    have bound := bg.real_jet_bound a ha u ⟨0, by
      rw [bgDomain]
      simpa using hu⟩
    rw [ref, realJet_eq_iteratedDeriv, norm_iteratedDeriv_ofReal βsmooth] at bound
    exact bound.trans bgBound
  have values : ∀ᶠ u in atTop, |β u| ≤ M := by
    simpa using jet 0 (by decide)
  have derivatives : ∀ᶠ u in atTop, |deriv β u| ≤ M := by
    simpa only [iteratedDeriv_one] using jet 1 (by decide)
  have value (u : ℝ) (hu : P.start < u) :
      P.referenceLog d u = affSum (F.coefficient d) P.referenceLog β u :=
    P.dependent_agreement d u hu child.1
  have rate (u : ℝ) (hu : P.start < u) :
      P.rate d u = ∑ l, F.coefficient d l * (P.scale l u * P.rate l u) + deriv β u := by
    rw [FreePath.rate, deriv_eq_of_eqOn value hu, (hasDerivAt_affSum fSmooth βsmooth u).deriv]
    rfl
  constructor
  · have lim := affine_weighted_limit G child.2.2.2 (fun _ _ => 1)
      (Eventually.of_forall fun _ => le_rfl)
      (fun _ _ => Eventually.of_forall fun _ => ⟨zero_le_one, le_rfl⟩) values
    refine lim.congr' ?_
    filter_upwards [eventually_gt_atTop P.start] with u hu
    simp only [mul_one]
    rw [value u hu]
    rfl
  · have floor : ∀ᶠ u in atTop, 1 ≤ P.rate j u :=
      (G.rate_diverges j).eventually (eventually_ge_atTop 1)
    have order (l : Fin m) (h : j < l) :
        ∀ᶠ u in atTop, 0 ≤ P.rate l u ∧ P.rate l u ≤ P.rate j u := by
      filter_upwards [(G.rate_diverges l).eventually (eventually_ge_atTop 0),
        eventually_gt_atTop G.commonStart] with u hn hu
      exact ⟨hn, (G.real_rate_order true j j l u (by rwa [G.common_start true j]) h).le⟩
    refine (affine_weighted_limit G child.2.2.2 P.rate floor order derivatives).congr' ?_
    filter_upwards [eventually_gt_atTop P.start] with u hu
    rw [rate u hu]

#print axioms interpolatedPath_dependent_limits

end Hilbert16.FramePolynomial.ChartRoomAssembly
