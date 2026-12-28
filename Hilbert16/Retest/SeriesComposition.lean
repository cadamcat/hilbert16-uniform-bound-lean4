import Hilbert16.Retest.CoefficientBlocks
import Hilbert16.Retest.IncrementAlphabet
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.WordSeries
/-!
# Composition coefficients of multilinear series

The blocks used to compose formal multilinear series are exactly the
nonempty blocks of an ordered coefficient word. Finite regrouping therefore
identifies the coefficient of a composed series with the outer series
evaluated on the inner coefficient sums, without convergence or symmetry
assumptions on either formal series.
-/

noncomputable section

open scoped BigOperators

namespace Hilbert16.Retest

universe u v w t

variable {Γ : Type u}

/-- Splitting a word along a composition picks exactly the original
positions specified by the composition's block embeddings. -/
theorem splitWrtComposition_eq_ofFn (word : List Γ) (A : Composition word.length) :
    word.splitWrtComposition A =
      List.ofFn (fun i : Fin A.length =>
        List.ofFn (fun j : Fin (A.blocksFun i) => word.get (A.embedding i j))) := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_ofFn]
    rw [List.getElem_splitWrtComposition]
    apply List.ext_getElem
    · simp only [List.length_drop, List.length_take, List.length_ofFn]
      rw [Nat.min_eq_left (A.sizeUpTo_le _), A.sizeUpTo_succ (by simpa using hi)]
      simp [Composition.blocksFun]
    · intro j hj hj'
      simp only [List.getElem_drop, List.getElem_take, List.getElem_ofFn,
        List.get_eq_getElem, Composition.coe_embedding]

/-- The sum of a nonempty strict-positive word belongs to the common
nonzero additive-closure alphabet. -/
theorem word_sum_mem_positiveClosureAlphabet [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {B : Set Γ} (hpos : ∀ b ∈ B, 0 < b)
    (word : List Γ) (hne : word ≠ []) (hword : ∀ a ∈ word, a ∈ B) :
    word.sum ∈ positiveClosureAlphabet B := by
  refine ⟨?_, ne_of_gt (List.sum_pos word (fun a ha => hpos a (hword a ha)) hne)⟩
  rw [AddSubmonoid.closure_eq_image_sum]
  exact ⟨word, hword, rfl⟩

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type t} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The split-list block evaluation is precisely the coefficient term
used by formal multilinear-series composition. -/
theorem splitWordWeight_eq_applyComposition (q : FormalMultilinearSeries ℝ F G)
    (p : FormalMultilinearSeries ℝ E F) (v : Γ → E)
    (word : List Γ) (A : Composition word.length) :
    tupleWordWeight (fun k a => q k (fun j =>
      tupleWordWeight (fun m b => p m (fun i => v (b i))) (a j)))
        (word.splitWrtComposition A) =
      q A.length (p.applyComposition A (fun j => v (word.get j))) := by
  rw [splitWrtComposition_eq_ofFn, tupleWordWeight_ofFn]
  simp_rw [tupleWordWeight_ofFn]
  rfl

/-- The complete coefficient fiber of a formal composition is the outer
multilinear series on the complete inner coefficient fibers. -/
theorem sum_coefficientWords_comp [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {B C : Set Γ} (hB : B.IsPWO) (hC : C.IsPWO)
    (hBpos : ∀ b ∈ B, 0 < b) (hCpos : ∀ c ∈ C, 0 < c)
    (hcover : ∀ word : List Γ, word ≠ [] → (∀ a ∈ word, a ∈ B) → word.sum ∈ C)
    (g : Γ) (q : FormalMultilinearSeries ℝ F G)
    (p : FormalMultilinearSeries ℝ E F) (v : Γ → E) :
    (∑ word ∈ (finite_coefficientWords hB hBpos g).toFinset,
      (q.comp p) word.length (fun j => v (word.get j))) =
      ∑ outer ∈ (finite_coefficientWords hC hCpos g).toFinset,
        q outer.length (fun i =>
          ∑ inner ∈ (finite_coefficientWords hB hBpos (outer.get i)).toFinset,
            p inner.length (fun j => v (inner.get j))) := by
  classical
  calc
    _ = ∑ word ∈ (finite_coefficientWords hB hBpos g).toFinset,
        ∑ A : Composition word.length,
          tupleWordWeight (fun k a => q k (fun j =>
            tupleWordWeight (fun m b => p m (fun i => v (b i))) (a j)))
              (word.splitWrtComposition A) := by
      apply Finset.sum_congr rfl
      intro word _
      simp_rw [splitWordWeight_eq_applyComposition]
      simp only [FormalMultilinearSeries.comp, sum_apply,
        FormalMultilinearSeries.compAlongComposition_apply]
    _ = _ := sum_coefficientWords_multilinear_blocks hB hC hBpos hCpos hcover g q
      (fun inner => p inner.length (fun j => v (inner.get j)))

/-- A prefix-left-finite strict-positive alphabet provides the full
formal composition identity with its actual nonzero additive closure. -/
theorem sum_coefficientWords_comp_positiveClosure {n : ℕ} {B : Set (FlagExponent n)}
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b) (g : FlagExponent n)
    (q : FormalMultilinearSeries ℝ F G) (p : FormalMultilinearSeries ℝ E F)
    (v : FlagExponent n → E) :
    (∑ word ∈ (finite_coefficientWords hB.isPWO hpos g).toFinset,
      (q.comp p) word.length (fun j => v (word.get j))) =
      ∑ outer ∈ (finite_coefficientWords (hB.positiveClosureAlphabet hpos).isPWO
        (positiveClosureAlphabet_positive hpos) g).toFinset,
        q outer.length (fun i =>
          ∑ inner ∈ (finite_coefficientWords hB.isPWO hpos (outer.get i)).toFinset,
            p inner.length (fun j => v (inner.get j))) :=
  sum_coefficientWords_comp hB.isPWO (hB.positiveClosureAlphabet hpos).isPWO hpos
    (positiveClosureAlphabet_positive hpos) (word_sum_mem_positiveClosureAlphabet hpos) g q p v

#print axioms splitWrtComposition_eq_ofFn
#print axioms word_sum_mem_positiveClosureAlphabet
#print axioms splitWordWeight_eq_applyComposition
#print axioms sum_coefficientWords_comp
#print axioms sum_coefficientWords_comp_positiveClosure

end Hilbert16.Retest
