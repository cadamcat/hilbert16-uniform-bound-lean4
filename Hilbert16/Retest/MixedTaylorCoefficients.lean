import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FiniteJet
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.IncrementAlphabet
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.TaylorExtraction
import Hilbert16.Retest.TaylorGerm
import Hilbert16.Retest.TaylorIncrementAddition
import Hilbert16.Retest.TaylorWordProduct
import Hilbert16.Retest.WordShuffle
/-!
# Mixed Taylor coefficients and ambient derivative evaluation

A mixed word contracts its right coordinate assignments against the left
Taylor jet of the corresponding actual ambient derivative germ. Grouping
the complete finite pair fiber by its two exponent sums then identifies
the left-word sum with the existing ordinary analytic Taylor evaluation.
-/

noncomputable section

open scoped BigOperators Pointwise

namespace Hilbert16.Retest

universe u v

variable {n : ℕ}

/-- Group complete pairs of positive coefficient words by their two
total exponents. The inner fiber is the product of the two word fibers. -/
theorem sum_pairedCoefficientWords_grouped {R : Type u} [AddCommMonoid R]
    {H : Set (FlagExponent n)} (hH : PrefixLeftFinite H) (hpos : ∀ b ∈ H, 0 < b)
    (g : FlagExponent n) (weight : List (FlagExponent n) × List (FlagExponent n) → R) :
    (∑ p ∈ (finite_pairedCoefficientWords hH.isPWO hpos g).toFinset, weight p) =
      ∑ k ∈ Finset.antidiagonal (hH.addSubmonoid_closure hpos).isPWO
          (hH.addSubmonoid_closure hpos).isPWO g,
        ∑ left ∈ (finite_coefficientWords hH.isPWO hpos k.1).toFinset,
          ∑ right ∈ (finite_coefficientWords hH.isPWO hpos k.2).toFinset,
            weight (left, right) := by
  classical
  let P := (finite_pairedCoefficientWords hH.isPWO hpos g).toFinset
  let K := Finset.antidiagonal (hH.addSubmonoid_closure hpos).isPWO
    (hH.addSubmonoid_closure hpos).isPWO g
  have hmap (p : List (FlagExponent n) × List (FlagExponent n)) (hp : p ∈ P) :
      (p.1.sum, p.2.sum) ∈ K := by
    have hp' : p ∈ pairedCoefficientWords H g := by simpa [P] using hp
    exact Finset.mem_antidiagonal.mpr
      ⟨(AddSubmonoid.closure H).list_sum_mem
          (fun b hb => AddSubmonoid.subset_closure (hp'.1 b hb)),
        (AddSubmonoid.closure H).list_sum_mem
          (fun b hb => AddSubmonoid.subset_closure (hp'.2.1 b hb)), hp'.2.2⟩
  change (∑ p ∈ P, weight p) = ∑ k ∈ K, _
  rw [← Finset.sum_fiberwise_of_maps_to hmap weight]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k.1 ∈ AddSubmonoid.closure H ∧ k.2 ∈ AddSubmonoid.closure H ∧
      k.1 + k.2 = g := Finset.mem_antidiagonal.mp hk
  have hfilter : P.filter (fun p => (p.1.sum, p.2.sum) = k) =
      (finite_coefficientWords hH.isPWO hpos k.1).toFinset ×ˢ
        (finite_coefficientWords hH.isPWO hpos k.2).toFinset := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨hp, heq⟩
      have hp' : p ∈ pairedCoefficientWords H g := by simpa [P] using hp
      exact ⟨⟨hp'.1, congrArg Prod.fst heq⟩, ⟨hp'.2.1, congrArg Prod.snd heq⟩⟩
    · rintro ⟨hl, hr⟩
      have hp' : p ∈ pairedCoefficientWords H g :=
        ⟨hl.1, hr.1, by rw [hl.2, hr.2]; exact hk'.2.2⟩
      exact ⟨by simpa [P] using hp', Prod.ext hl.2 hr.2⟩
  rw [hfilter, Finset.sum_product]

variable {Context : Type v} {c d : OrdinaryChart Context}

namespace OrdinaryChartMap

/-- A mixed contraction is a finite right coordinate sum of left
Taylor jets of actual ambient derivative germs. No weight is differentiated. -/
theorem mixedUnnormalizedTaylorJet_eq_sum_right (φ : OrdinaryChartMap c d)
    (Δ Γ : PositiveChartIncrements n c d) (left right : List (FlagExponent n)) (f : ChartGerm d) :
    φ.mixedUnnormalizedTaylorJet Δ Γ left right f =
      ∑ assignment : Fin right.length → Fin d.dimension,
        (∏ j, (Γ.value (assignment j)).coeff (right.get j)) *
          φ.unnormalizedTaylorJet Δ left (ChartGerm.iteratedJet (List.ofFn assignment) f) := by
  classical
  induction left generalizing f with
  | nil => exact φ.unnormalizedTaylorJet_eq_sum Γ right f
  | cons a left ih =>
      rw [mixedUnnormalizedTaylorJet_cons]
      simp_rw [ih, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro assignment _
      rw [unnormalizedTaylorJet_cons, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (Δ.value i).coeff a *
          ((∏ j, (Γ.value (assignment j)).coeff (right.get j)) *
            φ.unnormalizedTaylorJet Δ left
              (ChartGerm.iteratedJet (List.ofFn assignment) (ChartGerm.coordinateDerivative i f))) =
        (∏ j, (Γ.value (assignment j)).coeff (right.get j)) *
          ((Δ.value i).coeff a * φ.unnormalizedTaylorJet Δ left
            (ChartGerm.coordinateDerivative i (ChartGerm.iteratedJet (List.ofFn assignment) f)))
      rw [ChartGerm.iteratedJet_coordinateDerivative]
      ac_rfl

/-- After the two exact normalizations, the right weights are the
existing normalized slot weights, and the left term is the existing jet. -/
theorem mixedTaylorJet_eq_sum_right (φ : OrdinaryChartMap c d)
    (Δ Γ : PositiveChartIncrements n c d) (left right : List (FlagExponent n)) (f : ChartGerm d) :
    φ.mixedTaylorJet Δ Γ left right f =
      ∑ assignment : Fin right.length → Fin d.dimension,
        Γ.slotWeight right assignment *
          φ.taylorJet Δ left (ChartGerm.iteratedJet (List.ofFn assignment) f) := by
  rw [mixedTaylorJet, mixedUnnormalizedTaylorJet_eq_sum_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  rw [taylorJet_eq_normalization_mul]
  unfold PositiveChartIncrements.slotWeight
  ac_rfl

/-- Summing the left-word fiber gives the actual ordinary analytic
Taylor coefficient of each ambient right derivative germ. -/
theorem sum_mixedTaylorJet_left (φ : OrdinaryChartMap c d)
    (Δ Γ : PositiveChartIncrements n c d) {H : Set (FlagExponent n)}
    (hH : PrefixLeftFinite H) (hpos : ∀ b ∈ H, 0 < b) (hΔ : Δ.support ⊆ H)
    (a : FlagExponent n) (right : List (FlagExponent n)) (f : ChartGerm d) :
    (∑ left ∈ (finite_coefficientWords hH.isPWO hpos a).toFinset,
      φ.mixedTaylorJet Δ Γ left right f) =
      ∑ assignment : Fin right.length → Fin d.dimension,
        Γ.slotWeight right assignment *
          (φ.taylorGermRingHom Δ (ChartGerm.iteratedJet (List.ofFn assignment) f)).coeff a := by
  classical
  simp_rw [mixedTaylorJet_eq_sum_right]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro assignment _
  rw [φ.taylorGermRingHom_coeff_upperAlphabet Δ hH hpos hΔ, Finset.mul_sum]

/-- The complete analytic coefficient at summed increments is a finite
convolution of right slot weights with Taylor images of ambient derivatives. -/
theorem taylorGermRingHom_add_coeff_grouped (φ : OrdinaryChartMap c d)
    (Δ Γ : PositiveChartIncrements n c d) {H : Set (FlagExponent n)}
    (hH : PrefixLeftFinite H) (hpos : ∀ b ∈ H, 0 < b)
    (hΔ : Δ.support ⊆ H) (hΓ : Γ.support ⊆ H) (f : ChartGerm d) (g : FlagExponent n) :
    (φ.taylorGermRingHom (Δ.add Γ) f).coeff g =
      ∑ k ∈ Finset.antidiagonal (hH.addSubmonoid_closure hpos).isPWO
          (hH.addSubmonoid_closure hpos).isPWO g,
        ∑ right ∈ (finite_coefficientWords hH.isPWO hpos k.2).toFinset,
          ∑ assignment : Fin right.length → Fin d.dimension,
            Γ.slotWeight right assignment *
              (φ.taylorGermRingHom Δ
                (ChartGerm.iteratedJet (List.ofFn assignment) f)).coeff k.1 := by
  classical
  rw [φ.taylorGermRingHom_add_coeff Δ Γ hH hpos hΔ hΓ f g,
    sum_pairedCoefficientWords_grouped hH hpos]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro right _
  exact φ.sum_mixedTaylorJet_left Δ Γ hH hpos hΔ k.1 right f

end OrdinaryChartMap

#print axioms sum_pairedCoefficientWords_grouped
#print axioms OrdinaryChartMap.mixedUnnormalizedTaylorJet_eq_sum_right
#print axioms OrdinaryChartMap.mixedTaylorJet_eq_sum_right
#print axioms OrdinaryChartMap.sum_mixedTaylorJet_left
#print axioms OrdinaryChartMap.taylorGermRingHom_add_coeff_grouped

end Hilbert16.Retest
