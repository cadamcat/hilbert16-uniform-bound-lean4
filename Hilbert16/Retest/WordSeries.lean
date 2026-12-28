import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.OrdinaryGerm
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.SymmetricSeries
import Hilbert16.Retest.TaylorExtraction
import Hilbert16.Retest.TaylorGerm
import Hilbert16.Retest.TaylorMultilinear
import Hilbert16.Retest.TupleRegrouping
/-!
# Complete finite word sums for analytic coefficients

A finite coefficient-word fiber can be grouped by length and identified
with its fixed-length tuple fibers. The homogeneous permutation identity
then removes symmetrization under the complete word sum. As a result, each
actual Taylor-array coefficient is the finite sum of raw convergent series
coefficients at its ordinary argument. Only the complete coefficient sum
is asserted to be an analytic function of that argument.
-/

noncomputable section

open Filter
open scoped Topology BigOperators

namespace Hilbert16.Retest

universe u v w t

variable {Γ : Type u}

/-- Coefficient-word membership of a tuple's list is exactly membership
of the original tuple in the homogeneous coefficient fiber. -/
theorem coefficientTuples_ofFn_iff [AddCommMonoid Γ] {B : Set Γ} {k : ℕ} {g : Γ}
    {a : Fin k → Γ} :
    List.ofFn a ∈ coefficientWords B g ↔ a ∈ coefficientTuples B k g := by
  constructor
  · intro ha
    exact ⟨List.forall_mem_ofFn_iff.mp ha.1, (Fin.sum_ofFn a).symm.trans ha.2⟩
  · exact coefficientTuples_ofFn

/-- Every list of the specified length is the list of an actual tuple
with that length. -/
theorem exists_ofFn_of_length {word : List Γ} {k : ℕ} (h : word.length = k) :
    ∃ a : Fin k → Γ, List.ofFn a = word := by
  subst k
  exact ⟨word.get, List.ofFn_get word⟩

/-- Evaluate a length-indexed tuple weight on the actual positions of a
word, retaining its precise dependent length. -/
def tupleWordWeight {R : Type v} (F : (k : ℕ) → (Fin k → Γ) → R) (word : List Γ) : R :=
  F word.length word.get

/-- Converting a tuple to a word preserves every dependent tuple weight.
The length identification is eliminated explicitly. -/
theorem tupleWordWeight_ofFn {R : Type v} (F : (k : ℕ) → (Fin k → Γ) → R)
    {k : ℕ} (a : Fin k → Γ) : tupleWordWeight F (List.ofFn a) = F k a := by
  have hlen : (List.ofFn a).length = k := List.length_ofFn
  have hcast (m : ℕ) (h : m = k) :
      F m (fun j => a (Fin.cast h j)) = F k a := by
    subst m
    rfl
  calc
    _ = F (List.ofFn a).length (fun j => a (Fin.cast hlen j)) :=
      congrArg (F (List.ofFn a).length) (funext (List.get_ofFn a))
    _ = F k a := hcast _ hlen

/-- The sum over a fixed-length word fiber is exactly the sum over its
tuple fiber, for any additive dependent weight. -/
theorem sum_coefficientWords_length_eq_tuples [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {B : Set Γ} (hB : B.IsPWO)
    (hpos : ∀ b ∈ B, 0 < b) (g : Γ) (k : ℕ)
    {R : Type v} [AddCommMonoid R] (F : (k : ℕ) → (Fin k → Γ) → R) :
    (∑ word ∈ (finite_coefficientWords hB hpos g).toFinset with word.length = k,
      tupleWordWeight F word) =
      ∑ a ∈ (finite_coefficientTuples hB hpos k g).toFinset, F k a := by
  classical
  symm
  apply Finset.sum_bij (fun a _ => List.ofFn a)
  · intro a ha
    have ha' : a ∈ coefficientTuples B k g := by simpa using ha
    exact Finset.mem_filter.mpr ⟨by simpa using coefficientTuples_ofFn ha', List.length_ofFn⟩
  · intro a _ b _ hab
    exact List.ofFn_injective hab
  · intro word hw
    rcases Finset.mem_filter.mp hw with ⟨hword, hlen⟩
    rcases exists_ofFn_of_length hlen with ⟨a, ha⟩
    have ha' : a ∈ coefficientTuples B k g := by
      apply coefficientTuples_ofFn_iff.mp
      rw [ha]
      simpa using hword
    exact ⟨a, by simpa using ha', ha⟩
  · intro a _
    exact (tupleWordWeight_ofFn F a).symm

/-- Grouping by the finite set of actual word lengths accounts for
every word in the coefficient fiber exactly once. -/
theorem sum_coefficientWords_by_length [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {B : Set Γ} (hB : B.IsPWO)
    (hpos : ∀ b ∈ B, 0 < b) (g : Γ)
    {R : Type v} [AddCommMonoid R] (F : (k : ℕ) → (Fin k → Γ) → R) :
    (∑ word ∈ (finite_coefficientWords hB hpos g).toFinset, tupleWordWeight F word) =
      ∑ k ∈ (finite_coefficientWords hB hpos g).toFinset.image List.length,
        ∑ a ∈ (finite_coefficientTuples hB hpos k g).toFinset, F k a := by
  classical
  let W := (finite_coefficientWords hB hpos g).toFinset
  calc
    _ = ∑ k ∈ W.image List.length, ∑ word ∈ W with word.length = k,
        tupleWordWeight F word :=
      (Finset.sum_fiberwise_of_maps_to
        (fun word hw => Finset.mem_image_of_mem List.length hw) (tupleWordWeight F)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      exact sum_coefficientWords_length_eq_tuples hB hpos g k F

/-- Symmetrization disappears under the complete finite ordered-word
coefficient sum, with every homogeneous length treated separately. -/
theorem sum_coefficientWords_symmetrized [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {B : Set Γ} (hB : B.IsPWO)
    (hpos : ∀ b ∈ B, 0 < b) (g : Γ)
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : FormalMultilinearSeries ℝ E F) (v : Γ → E) :
    (∑ word ∈ (finite_coefficientWords hB hpos g).toFinset,
      symmetrizedCoefficient p word.length (fun j => v (word.get j))) =
      ∑ word ∈ (finite_coefficientWords hB hpos g).toFinset,
        p word.length (fun j => v (word.get j)) := by
  change (∑ word ∈ (finite_coefficientWords hB hpos g).toFinset,
    tupleWordWeight (fun k a => symmetrizedCoefficient p k (fun j => v (a j))) word) =
    ∑ word ∈ (finite_coefficientWords hB hpos g).toFinset,
      tupleWordWeight (fun k a => p k (fun j => v (a j))) word
  rw [sum_coefficientWords_by_length hB hpos g, sum_coefficientWords_by_length hB hpos g]
  apply Finset.sum_congr rfl
  intro k _
  exact sum_symmetrizedCoefficient hB hpos k g p v

variable {Context : Type t} {c d : OrdinaryChart Context} {n : ℕ}

namespace OrdinaryChartMap

/-- The complete finite coefficient sum of a pointwise chosen raw
multilinear series on the actual increment coefficient vectors. -/
def rawSeriesCoefficient (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d)
    (p : (Fin d.dimension → ℝ) → FormalMultilinearSeries ℝ (Fin d.dimension → ℝ) ℝ)
    (g : FlagExponent n) : (Fin c.dimension → ℝ) → ℝ :=
  fun z => ∑ word ∈
    (finite_coefficientWords Δ.prefixLeftFinite.isPWO Δ.support_positive g).toFinset,
      p (φ.toFun z) word.length (fun j => Δ.coefficientVector (word.get j) z)

/-- Each actual Taylor-array coefficient is the complete finite sum of
the raw coefficients of any genuine series at the nearby ordinary centers. -/
theorem taylorGermRingHom_coeff_of_series (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d)
    (f : (Fin d.dimension → ℝ) → ℝ) (hf : AnalyticAt ℝ f d.point)
    (p : (Fin d.dimension → ℝ) → FormalMultilinearSeries ℝ (Fin d.dimension → ℝ) ℝ)
    (hp : ∀ᶠ y in 𝓝 d.point, HasFPowerSeriesAt f (p y) y) (g : FlagExponent n) :
    ChartGerm.germHom c ((φ.taylorGermRingHom Δ (ChartGerm.ofFun f hf)).coeff g) =
      (φ.rawSeriesCoefficient Δ p g : Germ (𝓝 c.point) ℝ) := by
  classical
  rw [taylorGermRingHom_coeff, map_sum]
  have hword (word : List (FlagExponent n)) :=
    φ.taylorJet_eq_symmetrized_of_series Δ word f hf p hp
  simp_rw [hword]
  rw [← Germ.coe_sum]
  apply Germ.coe_eq.mpr
  filter_upwards [] with z
  simp only [Finset.sum_apply]
  exact sum_coefficientWords_symmetrized Δ.prefixLeftFinite.isPWO Δ.support_positive g
    (p (φ.toFun z)) (fun a => Δ.coefficientVector a z)

/-- The complete raw-series coefficient sum is analytic at the selected
ordinary point; individual chosen raw series terms require no regularity. -/
theorem analytic_rawSeriesCoefficient (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d)
    (f : (Fin d.dimension → ℝ) → ℝ) (hf : AnalyticAt ℝ f d.point)
    (p : (Fin d.dimension → ℝ) → FormalMultilinearSeries ℝ (Fin d.dimension → ℝ) ℝ)
    (hp : ∀ᶠ y in 𝓝 d.point, HasFPowerSeriesAt f (p y) y) (g : FlagExponent n) :
    AnalyticAt ℝ (φ.rawSeriesCoefficient Δ p g) c.point := by
  let a := (φ.taylorGermRingHom Δ (ChartGerm.ofFun f hf)).coeff g
  have heq : ((OrdinaryGerm.representative a.germ) : Germ (𝓝 c.point) ℝ) =
      (φ.rawSeriesCoefficient Δ p g : Germ (𝓝 c.point) ℝ) :=
    (OrdinaryGerm.germ_representative a.germ).trans
      (φ.taylorGermRingHom_coeff_of_series Δ f hf p hp g)
  exact (OrdinaryGerm.analytic_representative a.germ).congr (Germ.coe_eq.mp heq)

/-- The complete raw series sum represents the original analytic array
coefficient with its original source-chart tag. -/
theorem taylorGermRingHom_coeff_eq_ofFun_series (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d)
    (f : (Fin d.dimension → ℝ) → ℝ) (hf : AnalyticAt ℝ f d.point)
    (p : (Fin d.dimension → ℝ) → FormalMultilinearSeries ℝ (Fin d.dimension → ℝ) ℝ)
    (hp : ∀ᶠ y in 𝓝 d.point, HasFPowerSeriesAt f (p y) y) (g : FlagExponent n) :
    (φ.taylorGermRingHom Δ (ChartGerm.ofFun f hf)).coeff g =
      ChartGerm.ofFun (φ.rawSeriesCoefficient Δ p g)
        (φ.analytic_rawSeriesCoefficient Δ f hf p hp g) := by
  apply ChartGerm.germHom_injective c
  exact φ.taylorGermRingHom_coeff_of_series Δ f hf p hp g

end OrdinaryChartMap

#print axioms coefficientTuples_ofFn_iff
#print axioms exists_ofFn_of_length
#print axioms tupleWordWeight_ofFn
#print axioms sum_coefficientWords_length_eq_tuples
#print axioms sum_coefficientWords_by_length
#print axioms sum_coefficientWords_symmetrized
#print axioms OrdinaryChartMap.taylorGermRingHom_coeff_of_series
#print axioms OrdinaryChartMap.analytic_rawSeriesCoefficient
#print axioms OrdinaryChartMap.taylorGermRingHom_coeff_eq_ofFun_series

end Hilbert16.Retest
