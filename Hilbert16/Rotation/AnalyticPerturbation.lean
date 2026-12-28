import Hilbert16.Rotation.AnalyticRoots
import Hilbert16.Rotation.RootCount
/-!
# Simple roots near an isolated real analytic zero

A small level has a simple root for either sign at a zero of odd order. At a zero of even order,
a level with the sign of the leading coefficient has two simple roots.
-/

noncomputable section

namespace Hilbert16.Rotation

open Set Filter
open scoped Topology

/-- In every neighborhood of an isolated analytic zero, small nonzero levels have one simple
root in odd order, and two simple roots of opposite signs for the preferred level sign in even
order. -/
theorem isolated_analytic_small_level_roots {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hf0 : f 0 = 0)
    (hn : ¬ ∀ᶠ r in 𝓝 (0 : ℝ), f r = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ ∃ q η a : ℝ,
      0 < q ∧ q < ρ ∧ 0 < η ∧ a ≠ 0 ∧
      ∀ μ : ℝ, μ ≠ 0 → |μ| < η →
        (Odd m → ∃ r, -q < r ∧ r < q ∧ f r = μ ∧ deriv f r ≠ 0) ∧
        (Even m → 0 < μ * a →
          ∃ r₁ r₂, -q < r₁ ∧ r₁ < 0 ∧ 0 < r₂ ∧ r₂ < q ∧
            f r₁ = μ ∧ f r₂ = μ ∧ deriv f r₁ ≠ 0 ∧ deriv f r₂ ≠ 0) := by
  obtain ⟨m, hm, g, hg, hg0, hfactor⟩ := analytic_zero_has_finite_order_factor hf hf0 hn
  have hsign : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < g r * g 0 := by
    have hpos : 0 < g 0 * g 0 := mul_self_pos.mpr hg0
    exact (hg.continuousAt.mul continuousAt_const).eventually (isOpen_Ioi.mem_nhds hpos)
  have hderiv : ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 → deriv f r ≠ 0 := by
    simpa using eventually_nhdsWithin_iff.mp
      (analytic_deriv_ne_zero_punctured_of_factor hf hm hg hg0 hfactor)
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff.mp
    (hfactor.and (hsign.and (hf.eventually_continuousAt.and hderiv)))
  let q : ℝ := min δ ρ / 2
  have hq : 0 < q := by dsimp [q]; positivity
  have hqδ : q < δ := by dsimp [q]; linarith [min_le_left δ ρ]
  have hqρ : q < ρ := by dsimp [q]; linarith [min_le_right δ ρ]
  have hlocal' (r : ℝ) (hr : r ∈ Icc (-q) q) :
      f r = r ^ m * g r ∧ 0 < g r * g 0 ∧ ContinuousAt f r ∧
        (r ≠ 0 → deriv f r ≠ 0) := by
    apply hlocal
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.mpr hr).trans_lt hqδ
  have hL := hlocal' (-q) ⟨le_rfl, by linarith⟩
  have hR := hlocal' q ⟨by linarith, le_rfl⟩
  have hpow : 0 < q ^ m := pow_pos hq m
  have hgneL : g (-q) ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hL.2.1)).1
  have hgneR : g q ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hR.2.1)).1
  have hfL : f (-q) ≠ 0 := by
    rw [hL.1]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hq.ne')) hgneL
  have hfR : f q ≠ 0 := by
    rw [hR.1]
    exact mul_ne_zero (ne_of_gt hpow) hgneR
  have hgg : 0 < g (-q) * g q := mul_pos_transpose hL.2.1 hR.2.1
  have hodd : Odd m → f (-q) * f q < 0 := by
    intro hodd
    rw [hL.1, hR.1, hodd.neg_pow]
    have hpos : 0 < (q ^ m * q ^ m) * (g (-q) * g q) :=
      mul_pos (mul_pos hpow hpow) hgg
    nlinarith
  obtain ⟨η, hη, hroots⟩ := small_level_simple_roots hq
    (fun r hr => (hlocal' r hr).2.2.1.continuousWithinAt) hf0 hfL hfR hodd
    (fun r hr => (hlocal' r hr).2.2.2)
  refine ⟨m, hm, q, η, g 0, hq, hqρ, hη, hg0, ?_⟩
  intro μ hμ hμsmall
  have hroot := hroots μ hμ hμsmall
  refine ⟨hroot.1, ?_⟩
  intro heven hμa
  have hμgR : 0 < μ * g q := mul_pos_transpose hμa hR.2.1
  have hμgL : 0 < μ * g (-q) := mul_pos_transpose hμa hL.2.1
  apply hroot.2 heven
  · calc
      0 < q ^ m * (μ * g q) := mul_pos hpow hμgR
      _ = μ * f q := by rw [hR.1]; ring
  · calc
      0 < q ^ m * (μ * g (-q)) := mul_pos hpow hμgL
      _ = μ * f (-q) := by rw [hL.1, heven.neg_pow]; ring

end Hilbert16.Rotation
