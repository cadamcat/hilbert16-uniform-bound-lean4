import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.DependentLeadingLimits
import Hilbert16.FlagPaths.FiniteCapControl
/-! # The real gap from a dependent node to a free block -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

private theorem quotient_tendsto_zero {f g : ℝ → ℝ}
    (nonnegative : ∀ᶠ u in atTop, 0 ≤ f u) (positive : ∀ᶠ u in atTop, 0 < g u)
    (bound : ∀ ε > 0, ∀ᶠ u in atTop, f u ≤ ε * g u) :
    Tendsto (fun u => f u / g u) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [nonnegative, positive] with u hu hg
    exact ha.trans_le (div_nonneg hu hg.le)
  · intro a ha
    filter_upwards [positive, bound (a / 2) (by linarith)] with u hg hu
    exact ((div_le_iff₀ hg).2 hu).trans_lt (by linarith)

/-- In an uninterrupted free run, both the free logarithm and its rate are
negligible against the exponential of the last free logarithm and its rate.
The cap bound is applied to the fixed path, with its tuning unchanged.
Source: `02-flags.tex:470–487`. -/
private theorem freeRun_negligible
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (t : PacketTest F n b R)
    (rules : FollowsFreeRules t.path) {e j : Fin m} (order : e ≤ j)
    (run : ∀ l, e ≤ l → l ≤ j → l ∈ Set.range F.freeNode) :
    Tendsto (fun u => t.path.referenceLog e u / t.path.scale j u) atTop (𝓝 0) ∧
    Tendsto (fun u => t.path.rate e u / (t.path.scale j u * t.path.rate j u)) atTop (𝓝 0) := by
  let P := t.path
  let G := t.geometry
  have positive : ∀ᶠ u in atTop, 0 < P.rate j u :=
    (G.rate_diverges j).eventually (eventually_gt_atTop 0)
  have scales : Tendsto (P.scale j) atTop atTop :=
    Real.tendsto_exp_atTop.comp (G.reference_diverges j)
  have lastValue : Tendsto (fun u => P.referenceLog j u / P.scale j u) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, FreePath.scale, Real.exp_neg, div_eq_mul_inv, P] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (G.reference_diverges j)
  have lastRate : Tendsto (fun u => P.rate j u / (P.scale j u * P.rate j u)) atTop (𝓝 0) := by
    have inverse : Tendsto (fun u => (1 : ℝ) / P.scale j u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop scales
    refine inverse.congr' ?_
    filter_upwards [positive] with u hu
    have nonzero : P.scale j u ≠ 0 := (Real.exp_pos (P.referenceLog j u)).ne'
    field_simp [hu.ne', nonzero]
  rcases order.eq_or_lt with heq | hlt
  · subst e
    exact ⟨lastValue, lastRate⟩
  have gap (ε : ℝ) (hε : 0 < ε) := FamilyCapControl.member t rules hlt run hε
  have valueGap : Tendsto (fun u =>
      (P.referenceLog e u - P.referenceLog j u) / P.scale j u) atTop (𝓝 0) := by
    refine quotient_tendsto_zero ((G.gap_diverges e j hlt).eventually_ge_atTop 0)
      (Eventually.of_forall fun u => Real.exp_pos (P.referenceLog j u)) ?_
    exact fun ε hε => (gap ε hε).mono fun _ h => h.1
  have rateGap : Tendsto (fun u => (P.rate e u - P.rate j u) /
      (P.scale j u * P.rate j u)) atTop (𝓝 0) := by
    refine quotient_tendsto_zero ?_
      (positive.mono fun u hu => mul_pos (Real.exp_pos (P.referenceLog j u)) hu) ?_
    · filter_upwards [eventually_gt_atTop G.commonStart] with u hu
      exact sub_nonneg.mpr (G.real_rate_order true e e j u (by rwa [G.common_start]) hlt).le
    · intro ε hε
      exact (gap ε hε).mono fun u h => by
        simpa only [FreePath.scale, mul_assoc] using h.2
  constructor
  · apply (show Tendsto _ _ (𝓝 (0 : ℝ)) from by simpa only [add_zero] using valueGap.add lastValue).congr'
    exact Eventually.of_forall fun u => by
      change (P.referenceLog e u - P.referenceLog j u) / P.scale j u +
        P.referenceLog j u / P.scale j u = P.referenceLog e u / P.scale j u
      rw [← add_div, sub_add_cancel]
  · apply (show Tendsto _ _ (𝓝 (0 : ℝ)) from by simpa only [add_zero] using rateGap.add lastRate).congr'
    exact Eventually.of_forall fun u => by
      change (P.rate e u - P.rate j u) / (P.scale j u * P.rate j u) +
        P.rate j u / (P.scale j u * P.rate j u) = P.rate e u / (P.scale j u * P.rate j u)
      rw [← add_div, sub_add_cancel]

/-- At the end of a dependent block, the logarithmic gap to the ensuing free
run and its rate have the same limits as the dependent node on the two
leading-child scales. This is a statement on the actual selected chart
member. Source: `02-flags.tex:419–424,470–492`. -/
theorem interpolatedPath_dependent_free_gap_limits
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} (t : PacketTest F n b R)
    (I : InterpolatedMember E t) (rules : FollowsFreeRules t.path)
    {d e j : Fin m} (child : LeadingChild F d j) (order : e ≤ j)
    (run : ∀ l, e ≤ l → l ≤ j → l ∈ Set.range F.freeNode) :
    Tendsto (fun u => (t.path.referenceLog d u - t.path.referenceLog e u) / t.path.scale j u)
      atTop (𝓝 (F.coefficient d j)) ∧
    Tendsto (fun u => (t.path.rate d u - t.path.rate e u) / (t.path.scale j u * t.path.rate j u))
      atTop (𝓝 (F.coefficient d j)) := by
  obtain ⟨value, rate⟩ := interpolatedPath_dependent_limits E t I child
  obtain ⟨freeValue, freeRate⟩ := freeRun_negligible t rules order run
  exact ⟨by simpa only [sub_div, sub_zero] using value.sub freeValue,
    by simpa only [sub_div, sub_zero] using rate.sub freeRate⟩

#print axioms interpolatedPath_dependent_free_gap_limits

end Hilbert16.FramePolynomial.ChartRoomAssembly
