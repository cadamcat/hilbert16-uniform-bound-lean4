import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Hilbert16.Preparation.GermLocalRing
import Hilbert16.Preparation.Germs
import Hilbert16.Preparation.Statements
/-!
# Absence of zero divisors in real analytic germs

The identity principle on a ball shows that a product of analytic germs can
vanish only when one factor vanishes. Thus the local ring of real analytic
germs is an integral domain.
-/

namespace Hilbert16.Preparation

open Filter Metric
open scoped Topology

/-- A product of analytic functions has zero germ only if a factor has zero germ. -/
theorem analyticAt_mul_eq_zero_germ {n : ℕ} {f g : Space n → ℝ}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (hfg : f * g =ᶠ[𝓝 (0 : Space n)] 0) :
    f =ᶠ[𝓝 (0 : Space n)] 0 ∨ g =ᶠ[𝓝 (0 : Space n)] 0 := by
  classical
  by_cases h : f =ᶠ[𝓝 (0 : Space n)] 0
  · exact Or.inl h
  right
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (hf.eventually_analyticAt.and (hg.eventually_analyticAt.and hfg))
  have hfball : AnalyticOnNhd ℝ f (ball 0 r) := fun z hz => (hball hz).1
  have hgball : AnalyticOnNhd ℝ g (ball 0 r) := fun z hz => (hball hz).2.1
  have hex : ∃ z ∈ ball (0 : Space n) r, f z ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h (Filter.eventually_of_mem (ball_mem_nhds _ hr) hn)
  obtain ⟨z, hz, hfz⟩ := hex
  have hgzero : g =ᶠ[𝓝 z] 0 := by
    filter_upwards [(hfball z hz).continuousAt.eventually_ne hfz,
      isOpen_ball.mem_nhds hz] with w hw hwball
    exact (mul_eq_zero.mp (hball hwball).2.2).resolve_left hw
  have hgon := hgball.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_ball hz hgzero
  exact Filter.eventually_of_mem (ball_mem_nhds _ hr) hgon

/-- The real analytic germ ring has no zero divisors. -/
instance analyticGermNoZeroDivisors (n : ℕ) : NoZeroDivisors (AnalyticGerm n) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    rintro ⟨a, f, hf, rfl⟩ ⟨b, g, hg, rfl⟩ hab
    have hfg : f * g =ᶠ[𝓝 (0 : Space n)] 0 :=
      Germ.coe_eq.mp (congrArg Subtype.val hab)
    rcases analyticAt_mul_eq_zero_germ hf hg hfg with h | h
    · exact Or.inl (Subtype.ext (Germ.coe_eq.mpr h))
    · exact Or.inr (Subtype.ext (Germ.coe_eq.mpr h))

/-- The local ring of real analytic germs is an integral domain. -/
instance analyticGermIsDomain (n : ℕ) : IsDomain (AnalyticGerm n) :=
  NoZeroDivisors.to_isDomain (AnalyticGerm n)

end Hilbert16.Preparation
