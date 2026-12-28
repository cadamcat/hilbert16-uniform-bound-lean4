import Mathlib.Algebra.BigOperators.Fin
import Hilbert16.Retest.Support
import Hilbert16.Retest.SymmetricSeries
/-!
# Permutation regrouping of homogeneous coefficient fibers

Ordered exponent tuples with a fixed length and sum form a finite fiber
for a strict-positive well-partially-ordered support. Input permutations
are bijections of that fiber, including when some exponents repeat.
Consequently the complete finite coefficient sum of a symmetric average
equals the same sum of the original multilinear coefficients.
-/

noncomputable section

open scoped BigOperators

namespace Hilbert16.Retest

universe u v w

variable {Γ : Type u}

/-- Fixed-length ordered decompositions of an output exponent. -/
def coefficientTuples [AddCommMonoid Γ] (B : Set Γ) (k : ℕ) (g : Γ) :
    Set (Fin k → Γ) :=
  {a | (∀ j, a j ∈ B) ∧ (∑ j, a j) = g}

/-- The list of a coefficient tuple is one of the actual ordered
coefficient words, with the same sum and support. -/
theorem coefficientTuples_ofFn [AddCommMonoid Γ] {B : Set Γ} {k : ℕ} {g : Γ}
    {a : Fin k → Γ} (ha : a ∈ coefficientTuples B k g) :
    List.ofFn a ∈ coefficientWords B g :=
  ⟨List.forall_mem_ofFn_iff.mpr ha.1, (Fin.sum_ofFn a).trans ha.2⟩

/-- A fixed-length coefficient fiber is finite without requiring a finite
support alphabet or distinct exponent entries. -/
theorem finite_coefficientTuples [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {B : Set Γ} (hB : B.IsPWO)
    (hpos : ∀ b ∈ B, 0 < b) (k : ℕ) (g : Γ) :
    (coefficientTuples B k g).Finite :=
  Set.Finite.of_injOn (fun _ ha => coefficientTuples_ofFn ha)
    List.ofFn_injective.injOn (finite_coefficientWords hB hpos g)

/-- A permutation of the input positions acts bijectively on all tuples. -/
def coefficientTuplePermutation {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (Fin k → Γ) ≃ (Fin k → Γ) where
  toFun a := a ∘ σ
  invFun a := a ∘ σ.symm
  left_inv a := by funext j; simp [Function.comp_def]
  right_inv a := by funext j; simp [Function.comp_def]

/-- Reordering input positions preserves membership in a coefficient
fiber and preserves every repeated exponent's multiplicity. -/
theorem coefficientTuples_perm [AddCommMonoid Γ] {B : Set Γ} {k : ℕ} {g : Γ}
    {a : Fin k → Γ} (ha : a ∈ coefficientTuples B k g)
    (σ : Equiv.Perm (Fin k)) : a ∘ σ ∈ coefficientTuples B k g :=
  ⟨fun j => ha.1 (σ j), (Equiv.sum_comp σ a).trans ha.2⟩

/-- The ambient tuple permutation restricts to a bijection of the
specified coefficient fiber. -/
theorem mem_coefficientTuples_permutation_iff [AddCommMonoid Γ]
    {B : Set Γ} {k : ℕ} {g : Γ} (σ : Equiv.Perm (Fin k)) (a : Fin k → Γ) :
    coefficientTuplePermutation σ a ∈ coefficientTuples B k g ↔
      a ∈ coefficientTuples B k g := by
  constructor
  · intro ha
    simpa [coefficientTuplePermutation, Function.comp_def] using
      coefficientTuples_perm ha σ.symm
  · intro ha
    exact coefficientTuples_perm ha σ

/-- Summing over the actual finite tuple fiber is unchanged by a
permutation of input positions. -/
theorem sum_coefficientTuples_perm [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {B : Set Γ} (hB : B.IsPWO)
    (hpos : ∀ b ∈ B, 0 < b) (k : ℕ) (g : Γ) (σ : Equiv.Perm (Fin k))
    {R : Type v} [AddCommMonoid R] (F : (Fin k → Γ) → R) :
    (∑ a ∈ (finite_coefficientTuples hB hpos k g).toFinset, F (a ∘ σ)) =
      ∑ a ∈ (finite_coefficientTuples hB hpos k g).toFinset, F a := by
  classical
  apply Finset.sum_equiv (coefficientTuplePermutation (Γ := Γ) σ)
  · intro a
    simpa only [Set.Finite.mem_toFinset] using
      (mem_coefficientTuples_permutation_iff (B := B) (g := g) σ a).symm
  · intro a _
    rfl

/-- Over a complete homogeneous coefficient fiber, input permutation
averaging cancels its factorial exactly. This holds for arbitrary raw
multilinear coefficients, without a symmetry or analyticity assumption. -/
theorem sum_symmetrizedCoefficient [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {B : Set Γ} (hB : B.IsPWO)
    (hpos : ∀ b ∈ B, 0 < b) (k : ℕ) (g : Γ)
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : FormalMultilinearSeries ℝ E F) (v : Γ → E) :
    (∑ a ∈ (finite_coefficientTuples hB hpos k g).toFinset,
      symmetrizedCoefficient p k (fun j => v (a j))) =
      ∑ a ∈ (finite_coefficientTuples hB hpos k g).toFinset,
        p k (fun j => v (a j)) := by
  classical
  let S := (finite_coefficientTuples hB hpos k g).toFinset
  change (∑ a ∈ S, _) = ∑ a ∈ S, _
  calc
    _ = (k.factorial : ℝ)⁻¹ • ∑ a ∈ S, ∑ σ : Equiv.Perm (Fin k),
        p k (fun j => v (a (σ j))) := by
      simp only [symmetrizedCoefficient_apply, Finset.smul_sum]
    _ = (k.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin k), ∑ a ∈ S,
        p k (fun j => v (a (σ j))) := by rw [Finset.sum_comm]
    _ = (k.factorial : ℝ)⁻¹ • ∑ _σ : Equiv.Perm (Fin k), ∑ a ∈ S,
        p k (fun j => v (a j)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      exact sum_coefficientTuples_perm hB hpos k g σ (fun a => p k (fun j => v (a j)))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_smul]

#print axioms coefficientTuples_ofFn
#print axioms finite_coefficientTuples
#print axioms coefficientTuplePermutation
#print axioms coefficientTuples_perm
#print axioms mem_coefficientTuples_permutation_iff
#print axioms sum_coefficientTuples_perm
#print axioms sum_symmetrizedCoefficient

end Hilbert16.Retest
