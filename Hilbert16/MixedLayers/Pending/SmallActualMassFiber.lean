import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SmallActualSumDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:306–325,691–705,742–753`.

The mass filter depends only on the tree coordinate. Use G.summable to justify each mass fiber, then the product tsum formula and the geometric sum2 over the natural coordinate. Apply G.geometric after pulling out the nonnegative scale.
Constants: fiber bound exactly2*actualScale*G.ratio^M, uniformly in the inverse ratio and ordinary point. -/
theorem mixedSmall_actualMajorant_mass_fiber {S : MixedSpec} (G : MixedTreeCoefficients S) (Z : MixedSmallCoefficientBounds S) :
    ∀ ν (M : ℕ), (∑' i : MixedSmallActualIndex S,
      if i.2.mass = M then mixedSmallActualMajorant G ν i else 0) ≤
        (2 * mixedSmallActualScale S ν) * G.ratio ^ M := by
  intro ν M
  have hscale : 0 ≤ mixedSmallActualScale S ν := by
    unfold mixedSmallActualScale
    exact mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Z.prefactor_positive ν).le)
      (le_trans (by norm_num) Z.base_one)
  let fiber : OrderedMixedTree S → ℝ := fun T =>
    if T.mass = M then G.majorant T / (T.eventCount.factorial : ℝ) else 0
  have hfiber_nonneg (T : OrderedMixedTree S) : 0 ≤ fiber T := by
    simp only [fiber]
    split_ifs with h
    · exact div_nonneg (G.majorant_nonnegative T) (by positivity)
    · exact le_of_eq rfl
  have hfiber_le (T : OrderedMixedTree S) :
      fiber T ≤ G.majorant T / (T.eventCount.factorial : ℝ) := by
    simp only [fiber]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (G.majorant_nonnegative T) (by positivity)
  have hfiber_summable : Summable fiber :=
    G.summable.of_nonneg_of_le hfiber_nonneg hfiber_le
  have hfiber_bound : (∑' T : OrderedMixedTree S, fiber T) ≤ G.ratio ^ M := by
    simpa [fiber] using G.geometric M
  have hslow : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) := summable_geometric_two
  let productTerm : ℕ × OrderedMixedTree S → ℝ := fun p =>
    (mixedSmallActualScale S ν * fiber p.2) * (1 / 2 : ℝ) ^ p.1
  have hproduct : Summable productTerm := by
    have hnonneg : ∀ p, 0 ≤ productTerm p := by
      rintro ⟨m, T⟩
      dsimp [productTerm]
      exact mul_nonneg (mul_nonneg hscale (hfiber_nonneg T)) (by positivity)
    have hrows : ∀ m, Summable (fun T : OrderedMixedTree S => productTerm (m, T)) := by
      intro m
      simpa [productTerm, mul_assoc, mul_left_comm, mul_comm] using
        hfiber_summable.mul_left (mixedSmallActualScale S ν * (1 / 2 : ℝ) ^ m)
    have houter : Summable (fun m : ℕ => ∑' T : OrderedMixedTree S, productTerm (m, T)) := by
      have hrows_eq : (fun m : ℕ => ∑' T : OrderedMixedTree S, productTerm (m, T)) =
          (fun m => (mixedSmallActualScale S ν * ∑' T : OrderedMixedTree S, fiber T) *
            (1 / 2 : ℝ) ^ m) := by
        funext m
        calc
          (∑' T : OrderedMixedTree S, productTerm (m, T)) =
              (∑' T : OrderedMixedTree S, mixedSmallActualScale S ν * fiber T) *
                (1 / 2 : ℝ) ^ m := by
                  simp only [productTerm]
                  rw [tsum_mul_right]
          _ = (mixedSmallActualScale S ν * ∑' T : OrderedMixedTree S, fiber T) *
                (1 / 2 : ℝ) ^ m := by rw [tsum_mul_left]
      rw [hrows_eq]
      exact hslow.mul_left
        (mixedSmallActualScale S ν * ∑' T : OrderedMixedTree S, fiber T)
    exact (summable_prod_of_nonneg hnonneg).2 ⟨hrows, houter⟩
  have hrow (m : ℕ) : Summable (fun T : OrderedMixedTree S => productTerm (m, T)) := by
    simpa [productTerm, mul_assoc, mul_left_comm, mul_comm] using
      hfiber_summable.mul_left (mixedSmallActualScale S ν * (1 / 2 : ℝ) ^ m)
  have hrow_sum (m : ℕ) :
      (∑' T : OrderedMixedTree S, productTerm (m, T)) =
        (mixedSmallActualScale S ν * ∑' T : OrderedMixedTree S, fiber T) *
          (1 / 2 : ℝ) ^ m := by
    calc
      (∑' T : OrderedMixedTree S, productTerm (m, T)) =
          (∑' T : OrderedMixedTree S, mixedSmallActualScale S ν * fiber T) *
            (1 / 2 : ℝ) ^ m := by
              simp only [productTerm]
              rw [tsum_mul_right]
      _ = (mixedSmallActualScale S ν * ∑' T : OrderedMixedTree S, fiber T) *
            (1 / 2 : ℝ) ^ m := by rw [tsum_mul_left]
  have hterm_eq : (fun i : MixedSmallActualIndex S =>
      if i.2.mass = M then mixedSmallActualMajorant G ν i else 0) = productTerm := by
    funext i
    rcases i with ⟨m, T⟩
    simp [productTerm, fiber, mixedSmallActualMajorant]
  calc
    (∑' i : MixedSmallActualIndex S,
        if i.2.mass = M then mixedSmallActualMajorant G ν i else 0) =
        ∑' p : ℕ × OrderedMixedTree S, productTerm p := by rw [hterm_eq]
    _ = ∑' m : ℕ, ∑' T : OrderedMixedTree S, productTerm (m, T) :=
      hproduct.tsum_prod' hrow
    _ = ∑' m : ℕ,
        (mixedSmallActualScale S ν * ∑' T : OrderedMixedTree S, fiber T) *
          (1 / 2 : ℝ) ^ m := by
            apply tsum_congr
            exact hrow_sum
    _ = 2 * (mixedSmallActualScale S ν * ∑' T : OrderedMixedTree S, fiber T) := by
          rw [tsum_mul_left, tsum_geometric_two]
          ring
    _ ≤ (2 * mixedSmallActualScale S ν) * G.ratio ^ M := by
          calc
            2 * (mixedSmallActualScale S ν * ∑' T : OrderedMixedTree S, fiber T) ≤
                2 * (mixedSmallActualScale S ν * G.ratio ^ M) := by
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hfiber_bound hscale) (by norm_num)
            _ = (2 * mixedSmallActualScale S ν) * G.ratio ^ M := by ring

end Hilbert16.MixedLayers
