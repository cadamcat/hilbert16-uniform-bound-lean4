import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallActualSumDefs
/-! # Optimal truncation of analytic families with geometric mass decay -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- A normalized scalar Taylor coefficient. Source: `08-mixed.tex:742–753`. -/
def gevreyTaylorCoefficient (f : ℂ → ℂ) (q : ℕ) : ℂ := iteratedDeriv q f 0 / (q.factorial : ℂ)

/-- The finite polynomial of an individual analytic germ. Source: `08-mixed.tex:755–768`. -/
def gevreyTaylorPolynomial (f : ℂ → ℂ) (J : ℕ) (h : ℂ) : ℂ :=
  ∑ q ∈ Finset.range (J + 1), gevreyTaylorCoefficient f q * h ^ q

/-- A polynomial of summed coefficients, with no analytic extension of the actual sum at zero.
Source: `08-mixed.tex:755–768`. -/
def gevreySumPolynomial {I : Type*} (f : I → ℂ → ℂ) (J : ℕ) (h : ℂ) : ℂ :=
  ∑ q ∈ Finset.range (J + 1), (∑' i : I, gevreyTaylorCoefficient (f i) q) * h ^ q

/-- Uniform geometric data, selected before the analytic coefficient functions.
Source: `08-mixed.tex:737–768`. -/
structure GeometricGevreyData (I : Type*) where
  /-- Source: `08-mixed.tex:737–746`. -/
  mass : I → ℕ
  /-- Source: `08-mixed.tex:737–753`. -/
  majorant : I → ℝ
  /-- Source: `08-mixed.tex:737–746`. -/
  radius : ℝ
  /-- Source: `08-mixed.tex:737–746`. -/
  radius_positive : 0 < radius
  /-- Source: `08-mixed.tex:742–768`. -/
  ratio : ℝ
  /-- Source: `08-mixed.tex:742–768`. -/
  ratio_positive : 0 < ratio
  /-- Source: `08-mixed.tex:742–768`. -/
  ratio_small : ratio < 1
  /-- Source: `08-mixed.tex:742–768`. -/
  fiberConstant : ℝ
  /-- Source: `08-mixed.tex:742–768`. -/
  fiberConstant_positive : 0 < fiberConstant
  /-- Source: `08-mixed.tex:742–753`. -/
  nonnegative : ∀ i, 0 ≤ majorant i
  /-- Source: `08-mixed.tex:742–753`. -/
  summable : Summable majorant
  /-- Source: `08-mixed.tex:742–753`. -/
  moments : ∀ q : ℕ, Summable (fun i => majorant i * (1 + (mass i : ℝ)) ^ q)
  /-- Source: `08-mixed.tex:742–768`. -/
  geometric : ∀ M : ℕ, (∑' i : I, if mass i = M then majorant i else 0) ≤ fiberConstant * ratio ^ M

/-- The analytic functions vary after all geometric data and majorants have been fixed.
Source: `08-mixed.tex:737–768`. -/
structure GeometricGevreyFamily {I : Type*} (D : GeometricGevreyData I) (f : I → ℂ → ℂ) : Prop where
  /-- Source: `08-mixed.tex:737–746`. -/
  analytic : ∀ i, AnalyticOnNhd ℂ (f i) (Metric.closedBall 0 (D.radius / (1 + (D.mass i : ℝ))))
  /-- Source: `08-mixed.tex:737–746`. -/
  disk_bound : ∀ i h, ‖h‖ ≤ D.radius / (1 + (D.mass i : ℝ)) → ‖f i h‖ ≤ D.majorant i
  /-- Source: `08-mixed.tex:724–746,755–768`. -/
  cone_bound : ∀ i h, h ∈ mixedSmallTransverse → ‖f i h‖ ≤ D.majorant i

/-- A fixed small proportional cutoff. Source: `08-mixed.tex:755–768`. -/
def geometricGevreyCutoff (rho eta : ℝ) : ℝ := min 1 ((-Real.log eta) * rho / 16)

/-- A rate for a degree with a fixed lower budget, bounded by the geometric mass-tail rate.
Source: `08-mixed.tex:755–768,1215–1219`. -/
def geometricGevreyBudgetRate (rho eta eps : ℝ) : ℝ :=
  min (eps * Real.log 2) ((-Real.log eta) * rho / 16)

/-- An error rate at the pointwise optimal cutoff. Source: `08-mixed.tex:755–768`. -/
def geometricGevreyRate (rho eta : ℝ) : ℝ :=
  geometricGevreyBudgetRate rho eta (geometricGevreyCutoff rho eta)

/-- The fixed inverse-ratio neighborhood for the low-mass disk comparison.
Source: `08-mixed.tex:755–768`. -/
def geometricGevreySmallRadius (rho : ℝ) : ℝ := min 1 (rho / 4)

/-- A uniform error bound independent of the analytic functions. Source: `08-mixed.tex:755–768`. -/
def geometricGevreyBound {I : Type*} (D : GeometricGevreyData I) : ℝ :=
  2 * (∑' i : I, D.majorant i) +
    4 * D.fiberConstant * Real.exp ((-Real.log D.ratio) / 8) / (1 - Real.sqrt D.ratio)

/-- Elementary bounds on all fixed truncation parameters. Source: `08-mixed.tex:755–768`. -/
structure GeometricGevreyParameterFacts {I : Type*} (D : GeometricGevreyData I) : Prop where
  /-- Source: `08-mixed.tex:737–768`. -/
  cut_positive : 0 < geometricGevreyCutoff D.radius D.ratio
  /-- Source: `08-mixed.tex:737–768`. -/
  rate_positive : 0 < geometricGevreyRate D.radius D.ratio
  /-- Source: `08-mixed.tex:737–768`. -/
  bound_positive : 0 < geometricGevreyBound D
  /-- Source: `08-mixed.tex:737–768`. -/
  small_positive : 0 < geometricGevreySmallRadius D.radius
  /-- Source: `08-mixed.tex:737–768`. -/
  small_le : geometricGevreySmallRadius D.radius ≤ D.radius / 4
  /-- Source: `08-mixed.tex:737–768`. -/
  cut_le : geometricGevreyCutoff D.radius D.ratio ≤ (-Real.log D.ratio) * D.radius / 16
  /-- Source: `08-mixed.tex:737–768`. -/
  rate_low : geometricGevreyRate D.radius D.ratio ≤ geometricGevreyCutoff D.radius D.ratio * Real.log 2
  /-- Source: `08-mixed.tex:737–768`. -/
  rate_high : geometricGevreyRate D.radius D.ratio ≤ (-Real.log D.ratio) * D.radius / 8
  /-- Source: `08-mixed.tex:755–768,1215–1219`. -/
  budget_rate_high : ∀ eps, geometricGevreyBudgetRate D.radius D.ratio eps ≤ (-Real.log D.ratio) * D.radius / 8
  /-- Source: `08-mixed.tex:755–768,1215–1219`. -/
  floor_upper : ∀ t : ℝ, 0 < t → (⌊geometricGevreyCutoff D.radius D.ratio / t⌋₊ : ℝ) * t ≤
    geometricGevreyCutoff D.radius D.ratio
  /-- Source: `08-mixed.tex:755–768,1215–1219`. -/
  floor_lower : ∀ t : ℝ, 0 < t → geometricGevreyCutoff D.radius D.ratio / t ≤
    ((⌊geometricGevreyCutoff D.radius D.ratio / t⌋₊ + 1 : ℕ) : ℝ)
  /-- Source: `08-mixed.tex:737–768`. -/
  high_nonnegative : 0 ≤ 2 * D.fiberConstant * Real.exp ((-Real.log D.ratio) / 8) / (1 - Real.sqrt D.ratio)
  /-- Source: `08-mixed.tex:737–768`. -/
  bound_covers : 2 * (∑' i : I, D.majorant i) +
    2 * D.fiberConstant * Real.exp ((-Real.log D.ratio) / 8) / (1 - Real.sqrt D.ratio) ≤ geometricGevreyBound D

/-- Uniform normalized Taylor estimates used in the low/high mass decomposition.
Source: `08-mixed.tex:737–768`. -/
structure NormalizedTaylorCalculus : Prop where
  /-- Source: `08-mixed.tex:737–768`. -/
  coefficient : ∀ (f : ℂ → ℂ) (R C : ℝ), 0 < R → 0 ≤ C →
    AnalyticOnNhd ℂ f (Metric.closedBall 0 R) → (∀ h, ‖h‖ ≤ R → ‖f h‖ ≤ C) →
    ∀ q, ‖gevreyTaylorCoefficient f q‖ ≤ C / R ^ q
  /-- Source: `08-mixed.tex:737–768`. -/
  hasSum : ∀ (f : ℂ → ℂ) (R : ℝ), 0 < R → AnalyticOnNhd ℂ f (Metric.closedBall 0 R) →
    ∀ h, ‖h‖ < R → HasSum (fun q => gevreyTaylorCoefficient f q * h ^ q) (f h)
  /-- Source: `08-mixed.tex:737–768`. -/
  remainder : ∀ (f : ℂ → ℂ) (R C : ℝ), 0 < R → 0 ≤ C →
    AnalyticOnNhd ℂ f (Metric.closedBall 0 R) → (∀ h, ‖h‖ ≤ R → ‖f h‖ ≤ C) →
    ∀ J h, ‖h‖ ≤ R / 2 → ‖f h - gevreyTaylorPolynomial f J h‖ ≤ 2 * C * (‖h‖ / R) ^ (J + 1)
  /-- Source: `08-mixed.tex:737–768`. -/
  polynomial : ∀ (f : ℂ → ℂ) (R C : ℝ), 0 < R → 0 ≤ C →
    (∀ q, ‖gevreyTaylorCoefficient f q‖ ≤ C / R ^ q) → ∀ J h,
    ‖gevreyTaylorPolynomial f J h‖ ≤ C * (1 + ‖h‖ / R) ^ J

/-- Scalar mass-fiber comparison and geometric tails. Source: `08-mixed.tex:742–768`. -/
structure GeometricMassCalculus (I : Type*) : Prop where
  /-- Source: `08-mixed.tex:737–768`. -/
  weighted_sum : ∀ (mass : I → ℕ) (v : I → ℝ) (eta C : ℝ),
    (∀ i, 0 ≤ v i) → Summable v → 0 < eta → eta < 1 → 0 ≤ C →
    (∀ M : ℕ, (∑' i : I, if mass i = M then v i else 0) ≤ C * eta ^ M) →
    ∀ g : ℕ → ℝ, (∀ M, 0 ≤ g M) → Summable (fun M => eta ^ M * g M) →
    Summable (fun i => v i * g (mass i)) ∧
      (∑' i : I, v i * g (mass i)) ≤ C * ∑' M : ℕ, eta ^ M * g M
  /-- Source: `08-mixed.tex:737–768`. -/
  tail : ∀ (eta t : ℝ), 0 < eta → eta < 1 → 0 ≤ t →
    Summable (fun M : ℕ => if t < (M : ℝ) then eta ^ M else 0) ∧
    (∑' M : ℕ, if t < (M : ℝ) then eta ^ M else 0) ≤ Real.exp (Real.log eta * t) / (1 - eta)

/-- The actual sum is exponentially close to its optimal polynomial, uniformly in the analytic family.
Source: `08-mixed.tex:755–768`. -/
structure GeometricGevreyControl {I : Type*} (D : GeometricGevreyData I) : Prop where
  /-- Source: `08-mixed.tex:737–768`. -/
  coefficient_summable : ∀ f : I → ℂ → ℂ, GeometricGevreyFamily D f → ∀ q,
    Summable (fun i => gevreyTaylorCoefficient (f i) q)
  /-- Source: `08-mixed.tex:755–768,1215–1219`. -/
  comparison : ∀ eps : ℝ, 0 < eps → ∀ f : I → ℂ → ℂ, GeometricGevreyFamily D f →
    ∀ h ∈ mixedSmallTransverse, ‖h‖ < geometricGevreySmallRadius D.radius → ∀ J : ℕ,
    eps / ‖h‖ ≤ ((J + 1 : ℕ) : ℝ) → (J : ℝ) * ‖h‖ ≤ geometricGevreyCutoff D.radius D.ratio →
    ‖(∑' i : I, f i h) - gevreySumPolynomial f J h‖ ≤
      geometricGevreyBound D * Real.exp (-geometricGevreyBudgetRate D.radius D.ratio eps / ‖h‖)
  /-- Source: `08-mixed.tex:737–768`. -/
  optimal : ∀ f : I → ℂ → ℂ, GeometricGevreyFamily D f → ∀ h ∈ mixedSmallTransverse,
    ‖h‖ < geometricGevreySmallRadius D.radius →
    ‖(∑' i : I, f i h) - gevreySumPolynomial f
      ⌊geometricGevreyCutoff D.radius D.ratio / ‖h‖⌋₊ h‖ ≤
      geometricGevreyBound D * Real.exp (-geometricGevreyRate D.radius D.ratio / ‖h‖)

end Hilbert16.MixedLayers
