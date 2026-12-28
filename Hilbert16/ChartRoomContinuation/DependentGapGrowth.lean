import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.DependentBlockEndLimits
import Hilbert16.ChartRoomContinuation.DependentDifferenceLimits
import Hilbert16.ChartRoomContinuation.DependentLeadingLimits
import Hilbert16.FlagPaths.Blocks
/-! # Real growth at dependent chart nodes and gaps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
open scoped Topology

private theorem half_growth_of_scale_limits
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {j : Fin m} {f f' : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (rates : Tendsto (P.rate j) atTop atTop)
    (value : Tendsto (fun u => f u / P.scale j u) atTop (𝓝 a))
    (rate : Tendsto (fun u => f' u / (P.scale j u * P.rate j u)) atTop (𝓝 a)) :
    ∀ᶠ u in atTop, f u / 2 ≤ f' u := by
  filter_upwards [(tendsto_order.mp value).2 (2 * a) (by linarith),
    (tendsto_order.mp rate).1 (a / 2) (by linarith),
    rates.eventually_ge_atTop (2 : ℝ)] with u hvalue hrate large
  have hs : 0 < P.scale j u := Real.exp_pos _
  have hΛ : 0 < P.rate j u := by linarith
  have upper := (div_lt_iff₀ hs).mp hvalue
  have lower := (lt_div_iff₀ (mul_pos hs hΛ)).mp hrate
  have scaled := mul_le_mul_of_nonneg_left large (show 0 ≤ a / 2 * P.scale j u by positivity)
  nlinarith

/-- A dependent logarithm has eventual logarithmic growth at least one half.
Source: `02-flags.tex:419–424,501–508`. -/
theorem interpolatedPath_dependent_half_growth
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (I : InterpolatedMember E t) {d : Fin m} (hd : d ∉ range F.freeNode) :
    ∀ᶠ u in atTop, t.path.referenceLog d u / 2 ≤ t.path.rate d u := by
  obtain ⟨j, child⟩ := exists_leadingChild hd
  obtain ⟨value, rate⟩ := interpolatedPath_dependent_limits E t I child
  exact half_growth_of_scale_limits child.2.2.1 (t.geometry.rate_diverges j) value rate

/-- The gap of any ordered pair of dependent nodes has eventual logarithmic
growth at least one half. Source: `02-flags.tex:419–424,493–508`. -/
theorem interpolatedPath_dependent_gap_half_growth
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} (t : PacketTest F n b R)
    (I : InterpolatedMember E t) (rules : FollowsFreeRules t.path)
    {d e : Fin m} (hd : d ∉ range F.freeNode) (he : e ∉ range F.freeNode) (hde : d < e) :
    ∀ᶠ u in atTop, (t.path.referenceLog d u - t.path.referenceLog e u) / 2 ≤
      t.path.rate d u - t.path.rate e u := by
  obtain ⟨j, _, positive, _, value, rate⟩ :=
    interpolatedPath_dependent_difference_limits E t I rules hd he hde
  exact half_growth_of_scale_limits positive (t.geometry.rate_diverges j) value rate

/-- The gap across a dependent block end has eventual logarithmic growth at
least one half. Source: `02-flags.tex:470–492,501–508`. -/
theorem interpolatedPath_dependent_free_gap_half_growth
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} (t : PacketTest F n b R)
    (I : InterpolatedMember E t) (rules : FollowsFreeRules t.path)
    {d e j : Fin m} (child : LeadingChild F d j) (order : e ≤ j)
    (run : ∀ l, e ≤ l → l ≤ j → l ∈ range F.freeNode) :
    ∀ᶠ u in atTop, (t.path.referenceLog d u - t.path.referenceLog e u) / 2 ≤
      t.path.rate d u - t.path.rate e u := by
  obtain ⟨value, rate⟩ := interpolatedPath_dependent_free_gap_limits E t I rules child order run
  exact half_growth_of_scale_limits child.2.2.1 (t.geometry.rate_diverges j) value rate

#print axioms interpolatedPath_dependent_half_growth
#print axioms interpolatedPath_dependent_gap_half_growth
#print axioms interpolatedPath_dependent_free_gap_half_growth

end Hilbert16.FramePolynomial.ChartRoomAssembly
