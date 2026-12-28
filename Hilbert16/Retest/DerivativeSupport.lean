import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ArrayDerivation
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FiniteJet
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorExtraction
/-!
# Triangular logarithmic rates and derivative support

A logarithmic-rate exponent has zero coordinates before its owning slot
and a nonnegative coordinate at that slot. Later coordinates are unrestricted.
Its product with an Euler contribution preserves strict positivity, because
the Euler weight kills every term whose owning coordinate is zero. The full
ambient symbolic derivative therefore preserves both nonnegative and
strict-positive support.
-/

noncomputable section

open scoped BigOperators Pointwise

namespace Hilbert16.Retest

universe u v

variable {n k : ℕ} {R : Type u}

namespace FlagExponent

/-- Zero earlier coordinates and a nonnegative owning coordinate, with
no condition on the later coordinates of a logarithmic-rate exponent. -/
def LogRateExponent : {n : ℕ} → Fin n → FlagExponent n → Prop
  | 0, i, _ => Fin.elim0 i
  | _ + 1, i, g => Fin.cases (0 ≤ (ofLex g).1)
      (fun j => (ofLex g).1 = 0 ∧ LogRateExponent j (ofLex g).2) i

@[simp]
theorem logRateExponent_zero (g : FlagExponent (n + 1)) :
    LogRateExponent (0 : Fin (n + 1)) g ↔ 0 ≤ (ofLex g).1 := Iff.rfl

@[simp]
theorem logRateExponent_succ (i : Fin n) (g : FlagExponent (n + 1)) :
    LogRateExponent i.succ g ↔ (ofLex g).1 = 0 ∧ LogRateExponent i (ofLex g).2 := Iff.rfl

/-- A triangular rate exponent cannot erase the first positive coordinate
of a source term with nonzero owning-coordinate Euler weight. -/
theorem add_pos_of_logRateExponent (i : Fin n) {a b : FlagExponent n}
    (ha : 0 < a) (hi : coordinateHom i a ≠ 0) (hb : LogRateExponent i b) :
    0 < a + b := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      have hlex : (0 : ℝ) < (ofLex a).1 ∨
          (0 : ℝ) = (ofLex a).1 ∧ (0 : FlagExponent n) < (ofLex a).2 :=
        Prod.Lex.lt_iff.mp ha
      apply Prod.Lex.lt_iff.mpr
      change (0 : ℝ) < (ofLex a).1 + (ofLex b).1 ∨
        (0 : ℝ) = (ofLex a).1 + (ofLex b).1 ∧
          (0 : FlagExponent n) < (ofLex a).2 + (ofLex b).2
      cases i using Fin.cases with
      | zero =>
          change (ofLex a).1 ≠ 0 at hi
          change 0 ≤ (ofLex b).1 at hb
          have hhead : 0 < (ofLex a).1 := by
            rcases hlex with hhead | ⟨hhead, _⟩
            · exact hhead
            · exact False.elim (hi hhead.symm)
          exact Or.inl (add_pos_of_pos_of_nonneg hhead hb)
      | succ i =>
          change coordinateHom i (ofLex a).2 ≠ 0 at hi
          change (ofLex b).1 = 0 ∧ LogRateExponent i (ofLex b).2 at hb
          rcases hlex with hhead | ⟨hhead, htail⟩
          · apply Or.inl
            simpa only [hb.1, add_zero] using hhead
          · refine Or.inr ⟨?_, ih i htail hi hb.2⟩
            rw [← hhead, hb.1, add_zero]

end FlagExponent

namespace CoefficientArray

variable [CommRing R]

/-- Finite array sums are finite sums on every ordinary coefficient. -/
@[simp]
theorem coeff_sum {ι : Type v} (s : Finset ι) (a : ι → CoefficientArray n R)
    (g : FlagExponent n) : (∑ i ∈ s, a i).coeff g = ∑ i ∈ s, (a i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih => simp only [Finset.sum_insert hi, coeff_add, Pi.add_apply, ih]

/-- A symbolic derivative is supported on the old coefficient support
and the supports of its individual rate/Euler convolution contributions. -/
theorem support_symbolDerivativeHom_subset (δ : R →+ R)
    (ell : Fin k → FlagExponent n →+ R) (logRate : Fin k → CoefficientArray n R)
    (a : CoefficientArray n R) :
    Function.support (symbolDerivativeHom δ ell logRate a).coeff ⊆
      Function.support a.coeff ∪
        ⋃ i, Function.support (logRate i * eulerHom (ell i) a).coeff := by
  intro g hg
  change g ∈ Function.support
    ((coefficientMap δ a).coeff + (∑ i, logRate i * eulerHom (ell i) a).coeff) at hg
  rcases Function.support_add _ _ hg with hcoeff | hrate
  · exact Or.inl (support_coefficientMap_subset δ a hcoeff)
  · apply Or.inr
    change (∑ i, logRate i * eulerHom (ell i) a).coeff g ≠ 0 at hrate
    rw [coeff_sum] at hrate
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrate
    exact Set.mem_iUnion.mpr ⟨i, hi⟩

/-- Every surviving rate/Euler contribution from a nonnegative source
array has strictly positive exponent, including when the rate has negative
later coordinates. The real coefficient map need not be injective. -/
theorem support_rate_euler_positive (ρ : ℝ →+* R) (i : Fin n)
    (rate a : CoefficientArray n R)
    (hrate : ∀ g ∈ Function.support rate.coeff, FlagExponent.LogRateExponent i g)
    (ha : ∀ g ∈ Function.support a.coeff, 0 ≤ g) :
    ∀ g ∈ Function.support
      (rate * eulerHom (ρ.toAddMonoidHom.comp (FlagExponent.coordinateHom i)) a).coeff,
      0 < g := by
  intro g hg
  rcases support_mul_subset rate _ hg with ⟨γ, hγ, raw, hraw, hsum⟩
  have hsource : raw ∈ Function.support a.coeff := support_eulerHom_subset _ a hraw
  have hcoordinate : FlagExponent.coordinateHom i raw ≠ 0 := by
    intro hz
    exact hraw (by simp [hz])
  have hrawne : raw ≠ 0 := by
    intro hz
    exact hcoordinate (by simp [hz])
  have hrawpos : 0 < raw := lt_of_le_of_ne (ha raw hsource) (Ne.symm hrawne)
  change γ + raw = g at hsum
  rw [← hsum, add_comm]
  exact FlagExponent.add_pos_of_logRateExponent i hrawpos hcoordinate (hrate γ hγ)

/-- A full symbolic derivative preserves strict-positive source support.
The coefficient map is any additive map; positivity uses only its zero law. -/
theorem support_symbolDerivativeHom_positive (ρ : ℝ →+* R) (δ : R →+ R)
    (logRate : Fin n → CoefficientArray n R)
    (hrate : ∀ i g, g ∈ Function.support (logRate i).coeff → FlagExponent.LogRateExponent i g)
    (a : CoefficientArray n R) (ha : ∀ g ∈ Function.support a.coeff, 0 < g) :
    ∀ g ∈ Function.support
      (symbolDerivativeHom δ (fun i => ρ.toAddMonoidHom.comp (FlagExponent.coordinateHom i))
        logRate a).coeff, 0 < g := by
  intro g hg
  rcases support_symbolDerivativeHom_subset δ _ logRate a hg with hold | hnew
  · exact ha g hold
  · rcases Set.mem_iUnion.mp hnew with ⟨i, hi⟩
    exact support_rate_euler_positive ρ i (logRate i) a (hrate i)
      (fun h hh => (ha h hh).le) g hi

/-- Nonnegative source support remains nonnegative; only the ordinary
coefficient derivative can contribute at exponent zero. -/
theorem support_symbolDerivativeHom_nonnegative (ρ : ℝ →+* R) (δ : R →+ R)
    (logRate : Fin n → CoefficientArray n R)
    (hrate : ∀ i g, g ∈ Function.support (logRate i).coeff → FlagExponent.LogRateExponent i g)
    (a : CoefficientArray n R) (ha : ∀ g ∈ Function.support a.coeff, 0 ≤ g) :
    ∀ g ∈ Function.support
      (symbolDerivativeHom δ (fun i => ρ.toAddMonoidHom.comp (FlagExponent.coordinateHom i))
        logRate a).coeff, 0 ≤ g := by
  intro g hg
  rcases support_symbolDerivativeHom_subset δ _ logRate a hg with hold | hnew
  · exact ha g hold
  · rcases Set.mem_iUnion.mp hnew with ⟨i, hi⟩
    exact (support_rate_euler_positive ρ i (logRate i) a (hrate i) ha g hi).le

/-- At exponent zero a nonnegative source array has exactly its ordinary
coefficient derivative, with no formal monomial contribution. -/
theorem coeff_symbolDerivativeHom_zero (ρ : ℝ →+* R) (δ : R →+ R)
    (logRate : Fin n → CoefficientArray n R)
    (hrate : ∀ i g, g ∈ Function.support (logRate i).coeff → FlagExponent.LogRateExponent i g)
    (a : CoefficientArray n R) (ha : ∀ g ∈ Function.support a.coeff, 0 ≤ g) :
    (symbolDerivativeHom δ (fun i => ρ.toAddMonoidHom.comp (FlagExponent.coordinateHom i))
      logRate a).coeff 0 = δ (a.coeff 0) := by
  have hzero (i : Fin n) :
      (logRate i * eulerHom (ρ.toAddMonoidHom.comp (FlagExponent.coordinateHom i)) a).coeff 0 = 0 := by
    by_contra hne
    exact (lt_irrefl (0 : FlagExponent n))
      (support_rate_euler_positive ρ i (logRate i) a (hrate i) ha 0 hne)
  change δ (a.coeff 0) + (∑ i, logRate i *
    eulerHom (ρ.toAddMonoidHom.comp (FlagExponent.coordinateHom i)) a).coeff 0 = _
  simp only [coeff_sum, hzero, Finset.sum_const_zero, add_zero]

end CoefficientArray

variable {Context : Type v}

namespace TaggedDerivative

/-- Chart-tagged symbolic differentiation preserves strict-positive
support under the triangular support condition on the actual rates. -/
theorem arrayHom_support_positive (D : TaggedDerivative Context)
    (logRate : Fin n → CoefficientArray n (ChartGerm D.chart))
    (hrate : ∀ i g, g ∈ Function.support (logRate i).coeff → FlagExponent.LogRateExponent i g)
    (a : CoefficientArray n (ChartGerm D.chart))
    (ha : ∀ g ∈ Function.support a.coeff, 0 < g) :
    ∀ g ∈ Function.support (D.arrayHom logRate a).coeff, 0 < g :=
  CoefficientArray.support_symbolDerivativeHom_positive (ChartGerm.constantHom D.chart) _ _ hrate a ha

/-- The same ambient symbolic derivative preserves nonnegative support. -/
theorem arrayHom_support_nonnegative (D : TaggedDerivative Context)
    (logRate : Fin n → CoefficientArray n (ChartGerm D.chart))
    (hrate : ∀ i g, g ∈ Function.support (logRate i).coeff → FlagExponent.LogRateExponent i g)
    (a : CoefficientArray n (ChartGerm D.chart))
    (ha : ∀ g ∈ Function.support a.coeff, 0 ≤ g) :
    ∀ g ∈ Function.support (D.arrayHom logRate a).coeff, 0 ≤ g :=
  CoefficientArray.support_symbolDerivativeHom_nonnegative (ChartGerm.constantHom D.chart) _ _ hrate a ha

/-- The surviving exponent-zero coefficient is the actual derivative
of its ordinary germ in the named ambient chart. -/
theorem coeff_arrayHom_zero (D : TaggedDerivative Context)
    (logRate : Fin n → CoefficientArray n (ChartGerm D.chart))
    (hrate : ∀ i g, g ∈ Function.support (logRate i).coeff → FlagExponent.LogRateExponent i g)
    (a : CoefficientArray n (ChartGerm D.chart))
    (ha : ∀ g ∈ Function.support a.coeff, 0 ≤ g) :
    (D.arrayHom logRate a).coeff 0 = D.apply (a.coeff 0) :=
  CoefficientArray.coeff_symbolDerivativeHom_zero (ChartGerm.constantHom D.chart) _ _ hrate a ha

end TaggedDerivative

namespace ChartGerm

variable {c : OrdinaryChart Context}

/-- A fixed finite word of ambient symbolic derivatives. The first slot
is the outer derivative, as for ordinary iterated jets. -/
def arrayJet (logRate : Fin c.dimension → Fin n → CoefficientArray n (ChartGerm c)) :
    List (Fin c.dimension) → (CoefficientArray n (ChartGerm c) →+ CoefficientArray n (ChartGerm c))
  | [] => AddMonoidHom.id _
  | i :: word => (TaggedDerivative.arrayHom ⟨c, i⟩ (logRate i)).comp (arrayJet logRate word)

/-- Every fixed word of the actual symbolic derivatives retains
strict-positive support, allowing different independent slots in the word. -/
theorem arrayJet_support_positive
    (logRate : Fin c.dimension → Fin n → CoefficientArray n (ChartGerm c))
    (hrate : ∀ j i g, g ∈ Function.support (logRate j i).coeff → FlagExponent.LogRateExponent i g)
    (word : List (Fin c.dimension)) (a : CoefficientArray n (ChartGerm c))
    (ha : ∀ g ∈ Function.support a.coeff, 0 < g) :
    ∀ g ∈ Function.support (arrayJet logRate word a).coeff, 0 < g := by
  induction word with
  | nil => exact ha
  | cons i word ih =>
      exact TaggedDerivative.arrayHom_support_positive ⟨c, i⟩ (logRate i) (hrate i) _ ih

/-- A fixed word of ambient derivatives preserves nonnegative support. -/
theorem arrayJet_support_nonnegative
    (logRate : Fin c.dimension → Fin n → CoefficientArray n (ChartGerm c))
    (hrate : ∀ j i g, g ∈ Function.support (logRate j i).coeff → FlagExponent.LogRateExponent i g)
    (word : List (Fin c.dimension)) (a : CoefficientArray n (ChartGerm c))
    (ha : ∀ g ∈ Function.support a.coeff, 0 ≤ g) :
    ∀ g ∈ Function.support (arrayJet logRate word a).coeff, 0 ≤ g := by
  induction word with
  | nil => exact ha
  | cons i word ih =>
      exact TaggedDerivative.arrayHom_support_nonnegative ⟨c, i⟩ (logRate i) (hrate i) _ ih

/-- For a nonnegative source array the exponent-zero coefficient of each
symbolic derivative word is precisely the corresponding ordinary ambient jet. -/
theorem coeff_arrayJet_zero
    (logRate : Fin c.dimension → Fin n → CoefficientArray n (ChartGerm c))
    (hrate : ∀ j i g, g ∈ Function.support (logRate j i).coeff → FlagExponent.LogRateExponent i g)
    (word : List (Fin c.dimension)) (a : CoefficientArray n (ChartGerm c))
    (ha : ∀ g ∈ Function.support a.coeff, 0 ≤ g) :
    (arrayJet logRate word a).coeff 0 = iteratedJet word (a.coeff 0) := by
  induction word with
  | nil => rfl
  | cons i word ih =>
      change ((TaggedDerivative.arrayHom ⟨c, i⟩ (logRate i)) (arrayJet logRate word a)).coeff 0 =
        coordinateDerivative i (iteratedJet word (a.coeff 0))
      rw [TaggedDerivative.coeff_arrayHom_zero ⟨c, i⟩ (logRate i) (hrate i) _
        (arrayJet_support_nonnegative logRate hrate word a ha), ih]
      rfl

end ChartGerm

#print axioms FlagExponent.add_pos_of_logRateExponent
#print axioms CoefficientArray.coeff_sum
#print axioms CoefficientArray.support_symbolDerivativeHom_subset
#print axioms CoefficientArray.support_rate_euler_positive
#print axioms CoefficientArray.support_symbolDerivativeHom_positive
#print axioms CoefficientArray.support_symbolDerivativeHom_nonnegative
#print axioms CoefficientArray.coeff_symbolDerivativeHom_zero
#print axioms TaggedDerivative.arrayHom_support_positive
#print axioms TaggedDerivative.arrayHom_support_nonnegative
#print axioms TaggedDerivative.coeff_arrayHom_zero
#print axioms ChartGerm.arrayJet_support_positive
#print axioms ChartGerm.arrayJet_support_nonnegative
#print axioms ChartGerm.coeff_arrayJet_zero

end Hilbert16.Retest
