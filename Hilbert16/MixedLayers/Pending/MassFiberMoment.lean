import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.Weighted.Pending.GeometricMoments
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:306–325,742–753`.

Group nonnegative terms by mass. Each mass fiber is summable by hasum. Either use ENNReal.tsum_fiberwise and finiteness, or bound every finite partial sum after grouping its finite mass image by the full geometric moment. The already-proved GeometricMoments supplies summability of the scalar moment; transfer the bound back to real tsums. Constants: any index type; positive eta<1; no assumption that mass fibers are finite and no unproved global summability of the weighted family. -/
theorem mass_fiber_moment_summable {I : Type*} (a : I → ℝ) (mass : I → ℕ)
    (ha : ∀ i, 0 ≤ a i) (hasum : Summable a) (eta : ℝ) (heta : 0 < eta) (heta1 : eta < 1)
    (hgeom : ∀ M : ℕ, (∑' i : I, if mass i = M then a i else 0) ≤ eta ^ M) (q : ℕ) :
    Summable (fun i => a i * (1 + (mass i : ℝ)) ^ q) ∧
      (∑' i : I, a i * (1 + (mass i : ℝ)) ^ q) ≤
        ∑' M : ℕ, eta ^ M * (1 + (M : ℝ)) ^ q := by
  classical
  let g : ℕ → ℝ := fun M => ∑' i : I, if mass i = M then a i else 0
  have hg : ∀ M, g M = ∑' i : I, if mass i = M then a i else 0 := fun M => rfl
  have hgE : ∀ M, g M ≤ eta ^ M := fun M => hgeom M
  -- Each mass fiber is summable, being dominated termwise by `a`.
  have hfib : ∀ M : ℕ, Summable fun i : I => if mass i = M then a i else 0 := by
    intro M
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hasum
    · split_ifs with h <;> simp [ha i]
    · split_ifs with h
      · exact le_rfl
      · exact ha i
  -- The scalar moment series is summable.
  obtain ⟨K, hKpos, hKbound⟩ := geometric_moment_factorial_bound eta heta heta1
  have hmoment : Summable (fun M : ℕ => eta ^ M * (1 + (M : ℝ)) ^ q) := (hKbound q).1
  -- Every finite partial sum is bounded by the full scalar moment.
  have hkey : ∀ u : Finset I,
      ∑ i ∈ u, a i * (1 + (mass i : ℝ)) ^ q ≤
        ∑' M : ℕ, eta ^ M * (1 + (M : ℝ)) ^ q := by
    intro u
    rw [← Finset.sum_fiberwise_of_maps_to (s := u) (t := u.image mass) (g := mass)
      (fun i hi => Finset.mem_image_of_mem mass hi) (fun i => a i * (1 + (mass i : ℝ)) ^ q)]
    refine (Finset.sum_le_sum fun M _ => ?_).trans
      (hmoment.sum_le_tsum _ (fun M _ =>
        mul_nonneg (pow_nonneg heta.le M) (pow_nonneg (by positivity) q)))
    have hinner : ∑ i ∈ u.filter (fun i => mass i = M), a i * (1 + (mass i : ℝ)) ^ q
        = (1 + (M : ℝ)) ^ q * ∑ i ∈ u.filter (fun i => mass i = M), a i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.1 hi).2]
      ring
    have hle : ∑ i ∈ u.filter (fun i => mass i = M), a i ≤ g M := by
      have h := (hfib M).sum_le_tsum (u.filter (fun i => mass i = M))
        (fun i _ => by split_ifs with hh <;> simp [ha i])
      have hcongr : ∑ i ∈ u.filter (fun i => mass i = M),
            (if mass i = M then a i else 0)
          = ∑ i ∈ u.filter (fun i => mass i = M), a i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_filter] at hi
        simp [hi.2]
      rw [hcongr, ← hg M] at h
      exact h
    rw [hinner]
    calc
      (1 + (M : ℝ)) ^ q * ∑ i ∈ u.filter (fun i => mass i = M), a i
          ≤ (1 + (M : ℝ)) ^ q * g M :=
        mul_le_mul_of_nonneg_left hle (pow_nonneg (by positivity) q)
      _ ≤ (1 + (M : ℝ)) ^ q * eta ^ M :=
        mul_le_mul_of_nonneg_left (hgE M) (pow_nonneg (by positivity) q)
      _ = eta ^ M * (1 + (M : ℝ)) ^ q := by ring
  have hnonneg : ∀ i : I, 0 ≤ a i * (1 + (mass i : ℝ)) ^ q :=
    fun i => mul_nonneg (ha i) (pow_nonneg (by positivity) q)
  exact ⟨summable_of_sum_le hnonneg hkey, Real.tsum_le_of_sum_le hnonneg hkey⟩

end Hilbert16.MixedLayers
