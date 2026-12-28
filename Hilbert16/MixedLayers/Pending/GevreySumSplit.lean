import Hilbert16.MixedLayers.GeometricGevreyDefs
import Hilbert16.MixedLayers.SmallActualDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:737–768`.

Cone bounds and D.summable give summability of f_i(h). Every fixed coefficient family is summable by hcoeff, so the finite polynomial family and the difference are summable. Distribute the finite polynomial and its tsum, then split the summable difference by the low predicate and its complement.
Constants: exact finite degree J; arbitrary nonnegative split threshold t. -/
theorem gevrey_error_sum_split {I : Type*} (D : GeometricGevreyData I) (f : I → ℂ → ℂ)
    (hf : GeometricGevreyFamily D f)
    (hcoeff : ∀ q, Summable (fun i => gevreyTaylorCoefficient (f i) q))
    (h : ℂ) (hh : h ∈ mixedSmallTransverse) (J : ℕ) (t : ℝ) :
    (∑' i : I, f i h) - gevreySumPolynomial f J h =
      (∑' i : I, if (D.mass i : ℝ) ≤ t then f i h - gevreyTaylorPolynomial (f i) J h else 0) +
      ∑' i : I, if t < (D.mass i : ℝ) then f i h - gevreyTaylorPolynomial (f i) J h else 0 := by
  classical
  have hEval : Summable (fun i => f i h) :=
    Summable.of_norm_bounded D.summable fun i => hf.cone_bound i h hh
  have hPoly : Summable (fun i => gevreyTaylorPolynomial (f i) J h) := by
    unfold gevreyTaylorPolynomial
    exact summable_sum fun q hq => (hcoeff q).mul_right (h ^ q)
  have hPolySum : (∑' i : I, gevreyTaylorPolynomial (f i) J h) = gevreySumPolynomial f J h := by
    unfold gevreyTaylorPolynomial gevreySumPolynomial
    rw [Summable.tsum_finsetSum (fun q hq => (hcoeff q).mul_right (h ^ q))]
    apply Finset.sum_congr rfl
    intro q hq
    rw [(hcoeff q).tsum_mul_right]
  have hErr : Summable (fun i => f i h - gevreyTaylorPolynomial (f i) J h) :=
    hEval.sub hPoly
  have hLowIndicator :
      (∑' (i : ↥({j : I | (D.mass j : ℝ) ≤ t} : Set I)),
        (f i h - gevreyTaylorPolynomial (f i) J h)) =
        ∑' i : I, if (D.mass i : ℝ) ≤ t then
          f i h - gevreyTaylorPolynomial (f i) J h else 0 := by
    simpa [Set.indicator, Set.mem_setOf_eq] using
      (tsum_subtype {i : I | (D.mass i : ℝ) ≤ t}
        (fun i => f i h - gevreyTaylorPolynomial (f i) J h))
  have hHighIndicator :
      (∑' (i : ↥({j : I | (D.mass j : ℝ) ≤ t}ᶜ : Set I)),
        (f i h - gevreyTaylorPolynomial (f i) J h)) =
        ∑' i : I, if t < (D.mass i : ℝ) then
          f i h - gevreyTaylorPolynomial (f i) J h else 0 := by
    simpa [Set.indicator, Set.mem_setOf_eq, not_le] using
      (tsum_subtype ({i : I | (D.mass i : ℝ) ≤ t}ᶜ)
        (fun i => f i h - gevreyTaylorPolynomial (f i) J h))
  have hSplit :
      (∑' i : I, (f i h - gevreyTaylorPolynomial (f i) J h)) =
        (∑' i : I, if (D.mass i : ℝ) ≤ t then
            f i h - gevreyTaylorPolynomial (f i) J h else 0) +
          ∑' i : I, if t < (D.mass i : ℝ) then
            f i h - gevreyTaylorPolynomial (f i) J h else 0 := by
    calc
      (∑' i : I, (f i h - gevreyTaylorPolynomial (f i) J h)) =
          (∑' (i : ↥({j : I | (D.mass j : ℝ) ≤ t} : Set I)),
              (f i h - gevreyTaylorPolynomial (f i) J h)) +
            ∑' (i : ↥({j : I | (D.mass j : ℝ) ≤ t}ᶜ : Set I)),
              (f i h - gevreyTaylorPolynomial (f i) J h) :=
        (hErr.tsum_subtype_add_tsum_subtype_compl
          {i : I | (D.mass i : ℝ) ≤ t}).symm
      _ = _ + _ := by rw [hLowIndicator, hHighIndicator]
  calc
    (∑' i : I, f i h) - gevreySumPolynomial f J h =
        (∑' i : I, f i h) - ∑' i : I, gevreyTaylorPolynomial (f i) J h := by
          rw [hPolySum]
    _ = ∑' i : I, (f i h - gevreyTaylorPolynomial (f i) J h) := (hEval.tsum_sub hPoly).symm
    _ =
        (∑' i : I, if (D.mass i : ℝ) ≤ t then
            f i h - gevreyTaylorPolynomial (f i) J h else 0) +
          ∑' i : I, if t < (D.mass i : ℝ) then
            f i h - gevreyTaylorPolynomial (f i) J h else 0 := hSplit

end Hilbert16.MixedLayers
