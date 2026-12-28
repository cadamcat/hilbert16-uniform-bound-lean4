import Hilbert16.MixedLayers.GeometricGevreyDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:737–768`.

Generalize the finite-partial-sum proof for mass moments: group a finite subset by its finite mass image, bound each v fiber by the full summable fiber, and apply hgeom. The resulting finite sum is bounded by C times the convergent scalar weighted series. Nonnegative finite-sum bounds prove summability and the tsum inequality.
Constants: arbitrary nonnegative mass weight g, no assumption of finite mass fibers. -/
theorem mass_fiber_weighted_sum_le {I : Type*} (mass : I → ℕ) (v : I → ℝ) (eta C : ℝ)
    (hv : ∀ i, 0 ≤ v i) (hs : Summable v) (heta : 0 < eta) (heta1 : eta < 1) (hC : 0 ≤ C)
    (hgeom : ∀ M : ℕ, (∑' i : I, if mass i = M then v i else 0) ≤ C * eta ^ M)
    (g : ℕ → ℝ) (hg : ∀ M, 0 ≤ g M) (hgs : Summable (fun M => eta ^ M * g M)) :
    Summable (fun i => v i * g (mass i)) ∧
    (∑' i : I, v i * g (mass i)) ≤ C * ∑' M : ℕ, eta ^ M * g M := by
  classical
  let f : I → ℝ := fun i => v i * g (mass i)
  have hf_nonneg : ∀ i, 0 ≤ f i := fun i => mul_nonneg (hv i) (hg _)
  have hfinite : ∀ u : Finset I, ∑ i ∈ u, f i ≤ C * ∑' M : ℕ, eta ^ M * g M := by
    intro u
    have hdecomp :
        (∑ i ∈ u, f i) =
          ∑ M ∈ u.image mass, ∑ i ∈ u.filter (fun i => mass i = M), f i := by
      simpa [f] using
        (Finset.sum_fiberwise_of_maps_to (s := u) (t := u.image mass) (g := mass)
          (fun i hi => Finset.mem_image_of_mem mass hi) f).symm
    calc
      ∑ i ∈ u, f i =
          ∑ M ∈ u.image mass, ∑ i ∈ u.filter (fun i => mass i = M), f i := hdecomp
      _ ≤ ∑ M ∈ u.image mass, C * eta ^ M * g M := by
        apply Finset.sum_le_sum
        intro M hM
        have hfiber : Summable (fun i : I => if mass i = M then v i else 0) :=
          hs.of_nonneg_of_le
            (fun i => by
              by_cases h : mass i = M
              · simp [h, hv i]
              · simp [h])
            (fun i => by
              by_cases h : mass i = M
              · simp [h]
              · simp [h, hv i])
        have hpartial :
            (∑ i ∈ u.filter (fun i => mass i = M), v i) ≤
              ∑' i : I, if mass i = M then v i else 0 := by
          have h := hfiber.sum_le_tsum (u.filter (fun i => mass i = M))
            (fun i _ => by
              by_cases hM' : mass i = M
              · simp [hM', hv i]
              · simp [hM'])
          calc
            _ = ∑ i ∈ u.filter (fun i => mass i = M),
                  (if mass i = M then v i else 0) := by
              apply Finset.sum_congr rfl
              intro i hi
              simp [Finset.mem_filter.mp hi]
            _ ≤ _ := h
        have hinner :
            (∑ i ∈ u.filter (fun i => mass i = M), f i) =
              g M * ∑ i ∈ u.filter (fun i => mass i = M), v i := by
          calc
            _ = ∑ i ∈ u.filter (fun i => mass i = M), v i * g M := by
              apply Finset.sum_congr rfl
              intro i hi
              simp [f, Finset.mem_filter.mp hi]
            _ = (∑ i ∈ u.filter (fun i => mass i = M), v i) * g M := by
              rw [Finset.sum_mul]
            _ = _ := by ring
        calc
          _ = g M * ∑ i ∈ u.filter (fun i => mass i = M), v i := hinner
          _ ≤ g M * (∑' i : I, if mass i = M then v i else 0) :=
            mul_le_mul_of_nonneg_left hpartial (hg M)
          _ ≤ g M * (C * eta ^ M) := mul_le_mul_of_nonneg_left (hgeom M) (hg M)
          _ = C * eta ^ M * g M := by ring
      _ = ∑ M ∈ u.image mass, C * (eta ^ M * g M) := by
        apply Finset.sum_congr rfl
        intro M hM
        ring
      _ = C * ∑ M ∈ u.image mass, eta ^ M * g M := by
        rw [← Finset.mul_sum]
      _ ≤ C * ∑' M : ℕ, eta ^ M * g M := by
        apply mul_le_mul_of_nonneg_left
          (hgs.sum_le_tsum (u.image mass)
            (fun M _ => mul_nonneg (pow_nonneg heta.le _) (hg M))) hC
  have hsum : Summable f := summable_of_sum_le hf_nonneg hfinite
  have htsum : (∑' i : I, f i) ≤ C * ∑' M : ℕ, eta ^ M * g M :=
    hsum.tsum_le_of_sum_le hfinite
  exact ⟨by simpa [f] using hsum, by simpa [f] using htsum⟩

end Hilbert16.MixedLayers
