import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! # Quantitative real root selection on a fixed interval -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set

theorem derivative_lower_bound_secant {f g : ℝ → ℝ} {l u m : ℝ}
    (hf : ∀ t ∈ Icc l u, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc l u, m ≤ g t)
    {x y : ℝ} (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) (hxy : x ≤ y) :
    m * (y - x) ≤ f y - f x := by
  apply (convex_Icc l u).mul_sub_le_image_sub_of_le_deriv
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hf t (interior_subset ht)).deriv]; exact hg t (interior_subset ht))
    x hx y hy hxy

theorem derivative_lower_bound_distance {f g : ℝ → ℝ} {l u m : ℝ}
    (hf : ∀ t ∈ Icc l u, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc l u, m ≤ g t)
    {x y : ℝ} (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) :
    m * |y - x| ≤ |f y - f x| := by
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact (derivative_lower_bound_secant hf hg hx hy hxy).trans (le_abs_self _)
  · rw [abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hyx), abs_sub_comm (f y) (f x)]
    exact (derivative_lower_bound_secant hf hg hy hx hyx).trans (le_abs_self _)

/-- A derivative margin and a small value give a unique nearby real root,
with the derivative margin retained at that root. The entire interval is
fixed before imposing the small-value condition.
Source: 09-subdivision.tex:365–379,403–408. -/
theorem exists_unique_root_of_derivative_lower_bound
    {f g : ℝ → ℝ} {z r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hf : ∀ t ∈ Icc (z - r) (z + r), HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (z - r) (z + r), m ≤ g t)
    (hsmall : |f z| < m * r) :
    ∃ c ∈ Ioo (z - r) (z + r), f c = 0 ∧ m ≤ |g c| ∧
      m * |c - z| ≤ |f z| ∧
      ∀ w ∈ Icc (z - r) (z + r), f w = 0 → w = c := by
  have hinterval : z - r ≤ z + r := by linarith
  have hz : z ∈ Icc (z - r) (z + r) := ⟨by linarith, by linarith⟩
  have hl := derivative_lower_bound_secant hf hg (left_mem_Icc.mpr hinterval) hz hz.1
  have hu := derivative_lower_bound_secant hf hg hz (right_mem_Icc.mpr hinterval) hz.2
  have hleft : f (z - r) < 0 := by linarith [le_abs_self (f z)]
  have hright : 0 < f (z + r) := by linarith [neg_abs_le (f z)]
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hinterval
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt) ⟨hleft.le, hright.le⟩
  have hcl : z - r < c := by
    by_contra! h
    have heq : c = z - r := le_antisymm h hc.1
    rw [heq] at hfc
    linarith
  have hcu : c < z + r := by
    by_contra! h
    have heq : c = z + r := le_antisymm hc.2 h
    rw [heq] at hfc
    linarith
  refine ⟨c, ⟨hcl, hcu⟩, hfc, (hg c hc).trans (le_abs_self _), ?_, ?_⟩
  · simpa only [hfc, zero_sub, abs_neg] using derivative_lower_bound_distance hf hg hz hc
  · intro w hw hfw
    have hdist := derivative_lower_bound_distance hf hg hc hw
    rw [hfw, hfc, sub_self, abs_zero] at hdist
    have hzero : |w - c| = 0 := by nlinarith [abs_nonneg (w - c)]
    exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

/-- The root construction is independent of the sign of the derivative.
Source: 09-subdivision.tex:365–379,403–408. -/
theorem exists_unique_root_of_derivative_margin
    {f g : ℝ → ℝ} {z r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hf : ∀ t ∈ Icc (z - r) (z + r), HasDerivAt f (g t) t)
    (hg : (∀ t ∈ Icc (z - r) (z + r), m ≤ g t) ∨
      (∀ t ∈ Icc (z - r) (z + r), g t ≤ -m))
    (hsmall : |f z| < m * r) :
    ∃ c ∈ Ioo (z - r) (z + r), f c = 0 ∧ m ≤ |g c| ∧
      m * |c - z| ≤ |f z| ∧
      ∀ w ∈ Icc (z - r) (z + r), f w = 0 → w = c := by
  rcases hg with hg | hg
  · exact exists_unique_root_of_derivative_lower_bound hr hm hf hg hsmall
  · obtain ⟨c, hc, hfc, hgc, hdist, huniq⟩ :=
      exists_unique_root_of_derivative_lower_bound (f := fun t => -f t)
        (g := fun t => -g t) hr hm (fun t ht => (hf t ht).neg)
        (fun t ht => by linarith [hg t ht]) (by simpa only [abs_neg] using hsmall)
    refine ⟨c, hc, neg_eq_zero.mp hfc, ?_, ?_, ?_⟩
    · simpa only [abs_neg] using hgc
    · simpa only [abs_neg] using hdist
    · intro w hw hfw
      exact huniq w hw (by rw [hfw, neg_zero])

/-- A half-margin bound on derivative variation produces the full root
certificate. The small value may be imposed after this interval is fixed.
Source: 09-subdivision.tex:367–379. -/
theorem exists_unique_root_of_derivative_variation
    {f g : ℝ → ℝ} {z r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hf : ∀ t ∈ Icc (z - r) (z + r), HasDerivAt f (g t) t)
    (hgz : m ≤ |g z|)
    (hvariation : ∀ t ∈ Icc (z - r) (z + r), |g t - g z| ≤ m / 2)
    (hsmall : |f z| < (m / 2) * r) :
    ∃ c ∈ Ioo (z - r) (z + r), f c = 0 ∧ m / 2 ≤ |g c| ∧
      (m / 2) * |c - z| ≤ |f z| ∧
      ∀ w ∈ Icc (z - r) (z + r), f w = 0 → w = c := by
  apply exists_unique_root_of_derivative_margin hr (half_pos hm) hf _ hsmall
  by_cases hsign : 0 ≤ g z
  · left
    rw [abs_of_nonneg hsign] at hgz
    intro t ht
    have h := (abs_le.mp (hvariation t ht)).1
    linarith
  · right
    rw [abs_of_neg (lt_of_not_ge hsign)] at hgz
    intro t ht
    have h := (abs_le.mp (hvariation t ht)).2
    linarith

#print axioms derivative_lower_bound_secant
#print axioms derivative_lower_bound_distance
#print axioms exists_unique_root_of_derivative_lower_bound
#print axioms exists_unique_root_of_derivative_margin
#print axioms exists_unique_root_of_derivative_variation

end Hilbert16.ScalarSubdivision
