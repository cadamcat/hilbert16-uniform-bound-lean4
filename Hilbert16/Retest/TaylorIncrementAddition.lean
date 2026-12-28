import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CompositeIncrements
import Hilbert16.Retest.FiniteJet
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.IncrementAlphabet
import Hilbert16.Retest.JetProduct
import Hilbert16.Retest.JetSymmetry
import Hilbert16.Retest.OrdinaryGerm
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.TaylorExtraction
import Hilbert16.Retest.TaylorGerm
import Hilbert16.Retest.TaylorWordProduct
import Hilbert16.Retest.WordRegrouping
import Hilbert16.Retest.WordShuffle
/-!
# Finite Taylor expansion in a sum of positive increments

Mixed Taylor words contract two independent increment families against
the same ambient analytic germ. Positional partitions expand the sum of
the increments, retaining repetitions. The complete finite coefficient
sum cancels the shuffle multiplicity against its real factorial ratio.
-/

noncomputable section

open scoped BigOperators

namespace Hilbert16.Retest

universe u v

variable {Context : Type u} {c d : OrdinaryChart Context} {n : ℕ}

namespace PositiveChartIncrements

/-- Add actual increment arrays in each slot; cancellation may shrink
support, and every surviving exponent remains strictly positive. -/
def add (Δ Γ : PositiveChartIncrements n c d) : PositiveChartIncrements n c d where
  value i := Δ.value i + Γ.value i
  positive i g hg := by
    change g ∈ Function.support (Δ.value i + Γ.value i).coeff at hg
    rw [CoefficientArray.coeff_add] at hg
    rcases Function.support_add _ _ hg with hΔ | hΓ
    · exact Δ.positive i g hΔ
    · exact Γ.positive i g hΓ

@[simp]
theorem add_coeff (Δ Γ : PositiveChartIncrements n c d) (i : Fin d.dimension)
    (g : FlagExponent n) :
    ((Δ.add Γ).value i).coeff g = (Δ.value i).coeff g + (Γ.value i).coeff g := rfl

/-- Slotwise addition introduces no exponent outside the two actual
increment alphabets. -/
theorem support_add_subset (Δ Γ : PositiveChartIncrements n c d) :
    (Δ.add Γ).support ⊆ Δ.support ∪ Γ.support := by
  intro g hg
  rcases Set.mem_iUnion.mp hg with ⟨i, hi⟩
  change g ∈ Function.support (Δ.value i + Γ.value i).coeff at hi
  rw [CoefficientArray.coeff_add] at hi
  rcases Function.support_add _ _ hi with hΔ | hΓ
  · exact Or.inl (Set.mem_iUnion.mpr ⟨i, hΔ⟩)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hΓ⟩)

end PositiveChartIncrements

namespace OrdinaryChartMap

/-- Contract two ordered increment words against actual ambient jets.
The increment weights are multiplied after taking ambient derivatives. -/
def mixedUnnormalizedTaylorJet (φ : OrdinaryChartMap c d)
    (Δ Γ : PositiveChartIncrements n c d) :
    List (FlagExponent n) → List (FlagExponent n) → (ChartGerm d →+ ChartGerm c)
  | [], right => φ.unnormalizedTaylorJet Γ right
  | a :: left, right =>
      { toFun f := ∑ i : Fin d.dimension, (Δ.value i).coeff a *
          mixedUnnormalizedTaylorJet φ Δ Γ left right (ChartGerm.coordinateDerivativeHom i f)
        map_zero' := by simp
        map_add' f g := by simp only [map_add, mul_add, Finset.sum_add_distrib] }

@[simp]
theorem mixedUnnormalizedTaylorJet_nil_left (φ : OrdinaryChartMap c d)
    (Δ Γ : PositiveChartIncrements n c d) (right : List (FlagExponent n)) (f : ChartGerm d) :
    φ.mixedUnnormalizedTaylorJet Δ Γ [] right f = φ.unnormalizedTaylorJet Γ right f := rfl

@[simp]
theorem mixedUnnormalizedTaylorJet_cons (φ : OrdinaryChartMap c d)
    (Δ Γ : PositiveChartIncrements n c d) (a : FlagExponent n)
    (left right : List (FlagExponent n)) (f : ChartGerm d) :
    φ.mixedUnnormalizedTaylorJet Δ Γ (a :: left) right f =
      ∑ i : Fin d.dimension, (Δ.value i).coeff a *
        φ.mixedUnnormalizedTaylorJet Δ Γ left right (ChartGerm.coordinateDerivativeHom i f) := rfl

/-- A right increment position can be contracted first because the
actual ambient analytic coordinate derivatives commute. -/
theorem mixedUnnormalizedTaylorJet_cons_right (φ : OrdinaryChartMap c d)
    (Δ Γ : PositiveChartIncrements n c d) (left right : List (FlagExponent n))
    (b : FlagExponent n) (f : ChartGerm d) :
    φ.mixedUnnormalizedTaylorJet Δ Γ left (b :: right) f =
      ∑ j : Fin d.dimension, (Γ.value j).coeff b *
        φ.mixedUnnormalizedTaylorJet Δ Γ left right (ChartGerm.coordinateDerivativeHom j f) := by
  induction left generalizing f with
  | nil => rfl
  | cons a left ih =>
      simp only [mixedUnnormalizedTaylorJet_cons, ih, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      change (Δ.value i).coeff a * ((Γ.value j).coeff b *
          φ.mixedUnnormalizedTaylorJet Δ Γ left right
            (ChartGerm.coordinateDerivative j (ChartGerm.coordinateDerivative i f))) =
        (Γ.value j).coeff b * ((Δ.value i).coeff a *
          φ.mixedUnnormalizedTaylorJet Δ Γ left right
            (ChartGerm.coordinateDerivative i (ChartGerm.coordinateDerivative j f)))
      rw [ChartGerm.coordinateDerivative_comm j i f]
      ac_rfl

/-- With no right positions, only the left increment family is used. -/
@[simp]
theorem mixedUnnormalizedTaylorJet_nil_right (φ : OrdinaryChartMap c d)
    (Δ Γ : PositiveChartIncrements n c d) (left : List (FlagExponent n)) (f : ChartGerm d) :
    φ.mixedUnnormalizedTaylorJet Δ Γ left [] f = φ.unnormalizedTaylorJet Δ left f := by
  induction left generalizing f with
  | nil => rfl
  | cons a left ih => simp only [mixedUnnormalizedTaylorJet_cons, ih, unnormalizedTaylorJet_cons]

private theorem sum_listMap {α : Type u} {β : Type v} {R : Type*}
    [Fintype α] [AddCommMonoid R] (l : List β) (F : α → β → R) :
    (∑ i, (l.map (F i)).sum) = (l.map (fun p => ∑ i, F i p)).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp [Finset.sum_add_distrib, ih]

/-- Every position chooses one increment family. The list of partitions
preserves all multiplicities when exponent labels repeat. -/
theorem unnormalizedTaylorJet_add (φ : OrdinaryChartMap c d)
    (Δ Γ : PositiveChartIncrements n c d) (word : List (FlagExponent n)) (f : ChartGerm d) :
    φ.unnormalizedTaylorJet (Δ.add Γ) word f =
      ((derivativePartitions word).map (fun p =>
        φ.mixedUnnormalizedTaylorJet Δ Γ p.1 p.2 f)).sum := by
  induction word generalizing f with
  | nil => simp [derivativePartitions]
  | cons a word ih =>
      rw [unnormalizedTaylorJet_cons]
      simp only [PositiveChartIncrements.add_coeff, add_mul, Finset.sum_add_distrib, ih]
      simp only [derivativePartitions, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, mixedUnnormalizedTaylorJet_cons, mixedUnnormalizedTaylorJet_cons_right]
      simp only [← List.sum_map_mul_left, sum_listMap]

/-- Normalize each of the two mixed words by its own real factorial. -/
def mixedTaylorJet (φ : OrdinaryChartMap c d) (Δ Γ : PositiveChartIncrements n c d)
    (left right : List (FlagExponent n)) (f : ChartGerm d) : ChartGerm c :=
  ChartGerm.taylorNormalization c left.length * ChartGerm.taylorNormalization c right.length *
    φ.mixedUnnormalizedTaylorJet Δ Γ left right f

/-- The two real factorials exactly undo the two mixed normalizations. -/
theorem mixedUnnormalizedTaylorJet_eq_factorial_mul (φ : OrdinaryChartMap c d)
    (Δ Γ : PositiveChartIncrements n c d) (left right : List (FlagExponent n)) (f : ChartGerm d) :
    φ.mixedUnnormalizedTaylorJet Δ Γ left right f =
      ChartGerm.constantHom c (left.length.factorial : ℝ) *
        ChartGerm.constantHom c (right.length.factorial : ℝ) *
          φ.mixedTaylorJet Δ Γ left right f := by
  have hcancel (k : ℕ) : ChartGerm.constantHom c (k.factorial : ℝ) *
      ChartGerm.taylorNormalization c k = 1 := by
    rw [ChartGerm.taylorNormalization, ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), map_one]
  symm
  unfold mixedTaylorJet
  calc
    _ = (ChartGerm.constantHom c (left.length.factorial : ℝ) *
          ChartGerm.taylorNormalization c left.length) *
        (ChartGerm.constantHom c (right.length.factorial : ℝ) *
          ChartGerm.taylorNormalization c right.length) *
        φ.mixedUnnormalizedTaylorJet Δ Γ left right f := by ring
    _ = _ := by rw [hcancel, hcancel, one_mul, one_mul]

/-- The normalized positional expansion has exactly the same factorial
ratio as the complete finite shuffle regrouping theorem. -/
theorem taylorJet_add (φ : OrdinaryChartMap c d)
    (Δ Γ : PositiveChartIncrements n c d) (word : List (FlagExponent n)) (f : ChartGerm d) :
    φ.taylorJet (Δ.add Γ) word f =
      ((derivativePartitions word).map (fun p =>
        ChartGerm.constantHom c
          (((p.1.length.factorial : ℝ) * (p.2.length.factorial : ℝ)) /
            (word.length.factorial : ℝ)) * φ.mixedTaylorJet Δ Γ p.1 p.2 f)).sum := by
  rw [taylorJet_eq_normalization_mul, unnormalizedTaylorJet_add, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [mixedUnnormalizedTaylorJet_eq_factorial_mul]
  simp only [ChartGerm.taylorNormalization, div_eq_mul_inv, map_mul]
  ac_rfl

/-- Over the entire finite coefficient fiber, each pair of mixed words
occurs once after exact factorial cancellation of its shuffle count. -/
theorem sum_taylorJet_add (φ : OrdinaryChartMap c d)
    (Δ Γ : PositiveChartIncrements n c d) {H : Set (FlagExponent n)}
    (hH : H.IsPWO) (hpos : ∀ b ∈ H, 0 < b) (g : FlagExponent n) (f : ChartGerm d) :
    (∑ word ∈ (finite_coefficientWords hH hpos g).toFinset,
      φ.taylorJet (Δ.add Γ) word f) =
      ∑ p ∈ (finite_pairedCoefficientWords hH hpos g).toFinset,
        φ.mixedTaylorJet Δ Γ p.1 p.2 f := by
  simp_rw [taylorJet_add]
  exact normalized_partition_regroup hH hpos g (ChartGerm.constantHom c)
    (fun p => φ.mixedTaylorJet Δ Γ p.1 p.2 f)

/-- An actual analytic germ coefficient at the sum of increments is
the complete mixed-word sum over any common positive support bound. -/
theorem taylorGermRingHom_add_coeff (φ : OrdinaryChartMap c d)
    (Δ Γ : PositiveChartIncrements n c d) {H : Set (FlagExponent n)}
    (hH : PrefixLeftFinite H) (hpos : ∀ b ∈ H, 0 < b)
    (hΔ : Δ.support ⊆ H) (hΓ : Γ.support ⊆ H) (f : ChartGerm d) (g : FlagExponent n) :
    (φ.taylorGermRingHom (Δ.add Γ) f).coeff g =
      ∑ p ∈ (finite_pairedCoefficientWords hH.isPWO hpos g).toFinset,
        φ.mixedTaylorJet Δ Γ p.1 p.2 f := by
  have hsum : (Δ.add Γ).support ⊆ H :=
    (Δ.support_add_subset Γ).trans
      (fun _ hg => hg.elim (fun hb => hΔ hb) (fun hb => hΓ hb))
  rw [φ.taylorGermRingHom_coeff_upperAlphabet (Δ.add Γ) hH hpos hsum f g]
  exact φ.sum_taylorJet_add Δ Γ hH.isPWO hpos g f

end OrdinaryChartMap

#print axioms PositiveChartIncrements.add
#print axioms PositiveChartIncrements.support_add_subset
#print axioms OrdinaryChartMap.mixedUnnormalizedTaylorJet
#print axioms OrdinaryChartMap.mixedUnnormalizedTaylorJet_cons_right
#print axioms OrdinaryChartMap.mixedUnnormalizedTaylorJet_nil_right
#print axioms OrdinaryChartMap.unnormalizedTaylorJet_add
#print axioms OrdinaryChartMap.mixedTaylorJet
#print axioms OrdinaryChartMap.mixedUnnormalizedTaylorJet_eq_factorial_mul
#print axioms OrdinaryChartMap.taylorJet_add
#print axioms OrdinaryChartMap.sum_taylorJet_add
#print axioms OrdinaryChartMap.taylorGermRingHom_add_coeff

end Hilbert16.Retest
