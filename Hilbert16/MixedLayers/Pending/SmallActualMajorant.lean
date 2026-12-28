import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SmallActualSumDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:691–705,737–753`.

The scale is nonnegative by Z.prefactor_positive, the positive event base and c>=1. For each fixed q, the majorant times the mass moment factors into a summable tree moment from N.moment_summable and the geometric sequence(1/2)^m. Use product summability and pull out the fixed scale. The q0 case gives majorant_summable.
Constants: mass belongs only to the tree coordinate; geometric slow-exponential radius1/2. -/
theorem mixedSmall_actualMajorant_moments {S : MixedSpec} (G : MixedTreeCoefficients S) (lamRoom : ℝ)
    (N : MixedSmallNormalCoefficients G lamRoom) (Z : MixedSmallCoefficientBounds S) :
    (∀ ν i, 0 ≤ mixedSmallActualMajorant G ν i) ∧
    (∀ ν, Summable (mixedSmallActualMajorant G ν)) ∧
    ∀ ν q, Summable (fun i : MixedSmallActualIndex S =>
      mixedSmallActualMajorant G ν i * (1 + (i.2.mass : ℝ)) ^ q) := by
  have hscale (ν : ℝ) : 0 ≤ mixedSmallActualScale S ν := by
    unfold mixedSmallActualScale
    have hc : 0 ≤ (mixedSmallClusterBound S ν : ℝ) := Nat.cast_nonneg _
    have hp : 0 ≤ mixedSmallComponentPrefactor S ν := (Z.prefactor_positive ν).le
    have hb : 0 ≤ mixedSmallResidueBase S := le_trans (by norm_num) Z.base_one
    exact mul_nonneg (mul_nonneg hc hp) hb
  have hgeom : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hweighted (ν : ℝ) (q : ℕ) : Summable (fun i : MixedSmallActualIndex S =>
      mixedSmallActualMajorant G ν i * (1 + (i.2.mass : ℝ)) ^ q) := by
    let f : ℕ × OrderedMixedTree S → ℝ := fun p =>
      (mixedSmallActualScale S ν * mixedMassMomentMajorant G q p.2) * (1 / 2 : ℝ) ^ p.1
    have hf0 : ∀ p, 0 ≤ f p := by
      rintro ⟨m, T⟩
      dsimp [f]
      exact mul_nonneg
        (mul_nonneg (hscale ν) (by
          unfold mixedMassMomentMajorant
          exact mul_nonneg (div_nonneg (G.majorant_nonnegative T) (by positivity)) (by positivity)))
        (by positivity)
    have hs : Summable f := by
      change Summable (fun p : ℕ × OrderedMixedTree S =>
        (mixedSmallActualScale S ν * mixedMassMomentMajorant G q p.2) *
          (1 / 2 : ℝ) ^ p.1)
      rw [summable_prod_of_nonneg hf0]
      constructor
      · intro m
        simpa [f, mul_assoc, mul_comm, mul_left_comm] using
          (N.moment_summable q).mul_left
            (mixedSmallActualScale S ν * (1 / 2 : ℝ) ^ m)
      · have hrows : (fun m : ℕ => ∑' T : OrderedMixedTree S, f (m, T)) =
            (fun m =>
              (mixedSmallActualScale S ν * ∑' T : OrderedMixedTree S,
                mixedMassMomentMajorant G q T) * (1 / 2 : ℝ) ^ m) := by
          funext m
          calc
            (∑' T : OrderedMixedTree S, f (m, T)) =
                (∑' T : OrderedMixedTree S,
                  mixedSmallActualScale S ν * mixedMassMomentMajorant G q T) *
                  (1 / 2 : ℝ) ^ m := by
                    simp only [f]
                    rw [tsum_mul_right]
            _ = (mixedSmallActualScale S ν * ∑' T : OrderedMixedTree S,
                  mixedMassMomentMajorant G q T) * (1 / 2 : ℝ) ^ m := by
                    rw [tsum_mul_left]
        rw [hrows]
        exact hgeom.mul_left
          (mixedSmallActualScale S ν * ∑' T : OrderedMixedTree S,
            mixedMassMomentMajorant G q T)
    have heq : (fun i : MixedSmallActualIndex S =>
        mixedSmallActualMajorant G ν i * (1 + (i.2.mass : ℝ)) ^ q) = f := by
      funext i
      simp [f, mixedSmallActualMajorant, mixedSmallActualScale, mixedMassMomentMajorant]
      ring
    rw [heq]
    exact hs
  have hnonneg : ∀ ν i, 0 ≤ mixedSmallActualMajorant G ν i := by
    intro ν i
    unfold mixedSmallActualMajorant
    exact mul_nonneg
      (mul_nonneg (hscale ν)
        (div_nonneg (G.majorant_nonnegative i.2) (by positivity)))
      (by positivity)
  have hsum : ∀ ν, Summable (mixedSmallActualMajorant G ν) := by
    intro ν
    simpa using hweighted ν 0
  exact ⟨hnonneg, hsum, hweighted⟩

end Hilbert16.MixedLayers
