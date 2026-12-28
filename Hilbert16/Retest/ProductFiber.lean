import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.WordRegrouping
/-!
# Finite product coefficient fibers

Two raw terms and their positive increment words contribute to a product
coefficient when their output exponents add to the requested exponent.
The resulting fiber is finite. Grouping by those output exponents gives
the finite convolution of the two Taylor extractions.
-/

noncomputable section

open scoped BigOperators Pointwise

namespace Hilbert16.Retest

universe u

variable {n : ℕ}

private theorem word_sum_mem_closure {B : Set (FlagExponent n)}
    {word : List (FlagExponent n)} (h : ∀ b ∈ word, b ∈ B) :
    word.sum ∈ (AddSubmonoid.closure B : Set (FlagExponent n)) := by
  rw [AddSubmonoid.closure_eq_image_sum]
  exact ⟨word, h, rfl⟩

/-- A Taylor coefficient grouped into its raw exponent and total
increment exponent, retaining the actual ordered word fiber. -/
theorem extractTaylorCoefficient_grouped {R : Type u} [AddCommMonoid R]
    {A B : Set (FlagExponent n)} (hA : PrefixLeftFinite A) (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (weight : FlagExponent n × List (FlagExponent n) → R) (g : FlagExponent n) :
    extractTaylorCoefficient hA hB hpos weight g =
      ∑ p ∈ Finset.antidiagonal hA.isPWO
          (hB.addSubmonoid_closure hpos).isPWO g,
        ∑ word ∈ (finite_coefficientWords hB.isPWO hpos p.2).toFinset,
          weight (p.1, word) := by
  classical
  let U := (finite_taylorCoefficientFiber hA hB hpos g).toFinset
  let K := Finset.antidiagonal hA.isPWO (hB.addSubmonoid_closure hpos).isPWO g
  have hmap (p : FlagExponent n × List (FlagExponent n)) (hp : p ∈ U) :
      (p.1, p.2.sum) ∈ K := by
    have hp' : p ∈ taylorCoefficientFiber A B g := by simpa [U] using hp
    exact Finset.mem_antidiagonal.mpr
      ⟨hp'.1, word_sum_mem_closure hp'.2.1, hp'.2.2⟩
  change (∑ p ∈ U, weight p) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmap weight]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k.1 ∈ A ∧ k.2 ∈ (AddSubmonoid.closure B : Set (FlagExponent n)) ∧
      k.1 + k.2 = g := Finset.mem_antidiagonal.mp hk
  apply Finset.sum_bij (fun p _ => p.2)
  · intro p hp
    have hp' : p ∈ taylorCoefficientFiber A B g := by
      simpa [U] using (Finset.mem_filter.mp hp).1
    have heq := (Finset.mem_filter.mp hp).2
    have hw : p.2 ∈ coefficientWords B k.2 :=
      ⟨hp'.2.1, congrArg Prod.snd heq⟩
    simpa using hw
  · intro p hp q hq hpq
    have hpraw := congrArg Prod.fst (Finset.mem_filter.mp hp).2
    have hqraw := congrArg Prod.fst (Finset.mem_filter.mp hq).2
    exact Prod.ext (hpraw.trans hqraw.symm) hpq
  · intro word hw
    have hw' : word ∈ coefficientWords B k.2 := by simpa using hw
    have hp' : (k.1, word) ∈ taylorCoefficientFiber A B g :=
      ⟨hk'.1, hw'.1, by simpa only [hw'.2] using hk'.2.2⟩
    refine ⟨(k.1, word), Finset.mem_filter.mpr ⟨?_, Prod.ext rfl hw'.2⟩, rfl⟩
    simpa [U] using hp'
  · intro p hp
    have hraw := congrArg Prod.fst (Finset.mem_filter.mp hp).2
    exact congrArg weight (Prod.ext hraw rfl)

/-- Product contributions retain both raw terms and both increment words. -/
def productCoefficientFiber (A C B : Set (FlagExponent n)) (g : FlagExponent n) :
    Set ((FlagExponent n × List (FlagExponent n)) ×
      (FlagExponent n × List (FlagExponent n))) :=
  {p | p.1.1 ∈ A ∧ (∀ b ∈ p.1.2, b ∈ B) ∧
    p.2.1 ∈ C ∧ (∀ b ∈ p.2.2, b ∈ B) ∧
      (p.1.1 + p.1.2.sum) + (p.2.1 + p.2.2.sum) = g}

/-- Each fixed output pair has two finite Taylor fibers, and the possible
output pairs form a finite additive antidiagonal. -/
theorem finite_productCoefficientFiber {A C B : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hC : PrefixLeftFinite C) (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b) (g : FlagExponent n) :
    (productCoefficientFiber A C B g).Finite := by
  let S : Set (FlagExponent n) := AddSubmonoid.closure B
  have hS : PrefixLeftFinite S := hB.addSubmonoid_closure hpos
  have hK := Set.AddAntidiagonal.finite_of_isPWO (hA.add hS).isPWO (hC.add hS).isPWO g
  have hpieces : ∀ k ∈ Set.antidiagonal (A + S) (C + S) g,
      (taylorCoefficientFiber A B k.1 ×ˢ taylorCoefficientFiber C B k.2).Finite := by
    intro k _
    exact (finite_taylorCoefficientFiber hA hB hpos k.1).prod
      (finite_taylorCoefficientFiber hC hB hpos k.2)
  refine (hK.biUnion hpieces).subset ?_
  intro p hp
  have hk : (p.1.1 + p.1.2.sum, p.2.1 + p.2.2.sum) ∈
      Set.antidiagonal (A + S) (C + S) g :=
    ⟨⟨p.1.1, hp.1, p.1.2.sum, word_sum_mem_closure hp.2.1, rfl⟩,
      ⟨p.2.1, hp.2.2.1, p.2.2.sum, word_sum_mem_closure hp.2.2.2.1, rfl⟩,
      hp.2.2.2.2⟩
  exact Set.mem_biUnion hk
    ⟨⟨hp.1, hp.2.1, rfl⟩, ⟨hp.2.2.1, hp.2.2.2.1, rfl⟩⟩

/-- Grouping the actual product fiber by its two output exponents is
exactly the convolution of its two Taylor fiber sums. -/
theorem sum_productCoefficientFiber_grouped {R : Type u} [AddCommMonoid R]
    {A C B : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hC : PrefixLeftFinite C) (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b) (g : FlagExponent n)
    (weight : (FlagExponent n × List (FlagExponent n)) ×
      (FlagExponent n × List (FlagExponent n)) → R) :
    (∑ p ∈ (finite_productCoefficientFiber hA hC hB hpos g).toFinset, weight p) =
      ∑ k ∈ Finset.antidiagonal (hA.add (hB.addSubmonoid_closure hpos)).isPWO
          (hC.add (hB.addSubmonoid_closure hpos)).isPWO g,
        ∑ left ∈ (finite_taylorCoefficientFiber hA hB hpos k.1).toFinset,
          ∑ right ∈ (finite_taylorCoefficientFiber hC hB hpos k.2).toFinset,
            weight (left, right) := by
  classical
  let P := (finite_productCoefficientFiber hA hC hB hpos g).toFinset
  let K := Finset.antidiagonal (hA.add (hB.addSubmonoid_closure hpos)).isPWO
    (hC.add (hB.addSubmonoid_closure hpos)).isPWO g
  have hmap (p : (FlagExponent n × List (FlagExponent n)) ×
      (FlagExponent n × List (FlagExponent n))) (hp : p ∈ P) :
      (p.1.1 + p.1.2.sum, p.2.1 + p.2.2.sum) ∈ K := by
    have hp' : p ∈ productCoefficientFiber A C B g := by simpa [P] using hp
    exact Finset.mem_antidiagonal.mpr
      ⟨⟨p.1.1, hp'.1, p.1.2.sum, word_sum_mem_closure hp'.2.1, rfl⟩,
        ⟨p.2.1, hp'.2.2.1, p.2.2.sum, word_sum_mem_closure hp'.2.2.2.1, rfl⟩,
        hp'.2.2.2.2⟩
  change (∑ p ∈ P, weight p) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmap weight]
  apply Finset.sum_congr rfl
  intro k hk
  have hkg : k.1 + k.2 = g := (Finset.mem_antidiagonal.mp hk).2.2
  have hfilter :
      {p ∈ P | (p.1.1 + p.1.2.sum, p.2.1 + p.2.2.sum) = k} =
        (finite_taylorCoefficientFiber hA hB hpos k.1).toFinset ×ˢ
          (finite_taylorCoefficientFiber hC hB hpos k.2).toFinset := by
    ext p
    simp only [Finset.mem_filter, P, Set.Finite.mem_toFinset, Finset.mem_product]
    constructor
    · rintro ⟨hp, heq⟩
      exact ⟨⟨hp.1, hp.2.1, congrArg Prod.fst heq⟩,
        ⟨hp.2.2.1, hp.2.2.2.1, congrArg Prod.snd heq⟩⟩
    · rintro ⟨hl, hr⟩
      exact ⟨⟨hl.1, hl.2.1, hr.1, hr.2.1, by rw [hl.2.2, hr.2.2, hkg]⟩,
        Prod.ext hl.2.2 hr.2.2⟩
  rw [hfilter, Finset.sum_product]

#print axioms extractTaylorCoefficient_grouped
#print axioms finite_productCoefficientFiber
#print axioms sum_productCoefficientFiber_grouped

end Hilbert16.Retest
